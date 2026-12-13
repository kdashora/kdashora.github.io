/* Kushagra Dashora — portfolio interactions */
(() => {
  "use strict";
  const reduced = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  const $ = (s, r = document) => r.querySelector(s);
  const $$ = (s, r = document) => Array.from(r.querySelectorAll(s));

  /* ---------- Nav ---------- */
  const nav = $("#nav");
  const toggle = $(".nav-toggle");
  const links = $("#nav-links");
  const onScrollNav = () => nav.classList.toggle("scrolled", window.scrollY > 40);
  onScrollNav();
  window.addEventListener("scroll", onScrollNav, { passive: true });
  toggle.addEventListener("click", () => {
    const open = toggle.getAttribute("aria-expanded") === "true";
    toggle.setAttribute("aria-expanded", String(!open));
    links.classList.toggle("open", !open);
  });
  $$("a", links).forEach(a => a.addEventListener("click", () => {
    toggle.setAttribute("aria-expanded", "false");
    links.classList.remove("open");
  }));
  const navMap = new Map($$("a[href^='#']", links).map(a => [a.getAttribute("href").slice(1), a]));
  const sectionIO = new IntersectionObserver(entries => {
    entries.forEach(e => {
      const a = navMap.get(e.target.id);
      if (a && e.isIntersecting) { navMap.forEach(l => l.classList.remove("active")); a.classList.add("active"); }
    });
  }, { rootMargin: "-45% 0px -50% 0px" });
  navMap.forEach((_, id) => { const s = document.getElementById(id); if (s) sectionIO.observe(s); });

  /* ---------- Live circuit board ---------- */
  const cv = $("#board");
  const hero = cv.parentElement;
  const ctx = cv.getContext("2d");
  const COL = { mask: "#0a281e", trace: "#7d6136", traceHi: "#f5d08f", pad: "#c49a55", chip: "#07170f", silk: "rgba(238,240,228,0.34)" };
  const DIRS = [[1, 0], [1, 1], [0, 1], [-1, 1], [-1, 0], [-1, -1], [0, -1], [1, -1]].map(([x, y]) => { const l = Math.hypot(x, y); return [x / l, y / l]; });

  let W = 0, H = 0, dpr = 1, g = 20, sp = 10, lw = 2.2;
  let lines = [], chips = [], parts = [], samples = [];
  let baseCv, brightCv, probeCv;
  let pulses = [], rings = [];
  let mouse = { x: 0, y: 0, on: false };
  let introStart = 0, introDur = 1500, introDone = false;
  let visible = true, rafId = 0, last = 0, spawnAcc = 0;
  let seed = 7;
  const rand = () => { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
  const ri = (a, b) => a + Math.floor(rand() * (b - a + 1));
  const mkCanvas = () => { const c = document.createElement("canvas"); c.width = W * dpr; c.height = H * dpr; const x = c.getContext("2d"); x.setTransform(dpr, 0, 0, dpr, 0, 0); return [c, x]; };

  // Spatial hash for keeping traces apart
  let occ;
  const CELL = 8;
  const key = (cx, cy) => cx * 100003 + cy;
  const occAdd = (x, y) => { const k = key(Math.floor(x / CELL), Math.floor(y / CELL)); let a = occ.get(k); if (!a) occ.set(k, a = []); a.push(x, y); };
  const occHit = (x, y, r) => {
    const cx = Math.floor(x / CELL), cy = Math.floor(y / CELL), n = Math.ceil(r / CELL);
    for (let i = -n; i <= n; i++) for (let j = -n; j <= n; j++) {
      const a = occ.get(key(cx + i, cy + j)); if (!a) continue;
      for (let k = 0; k < a.length; k += 2) if ((a[k] - x) ** 2 + (a[k + 1] - y) ** 2 < r * r) return true;
    }
    return false;
  };
  const occRect = (x, y, w, h, pad) => { for (let px = x - pad; px <= x + w + pad; px += CELL / 2) for (let py = y - pad; py <= y + h + pad; py += CELL / 2) occAdd(px, py); };

  function offsetPolyline(pts, off) {
    const out = [];
    for (let i = 0; i < pts.length; i++) {
      const p = pts[i];
      const a = i > 0 ? norm(sub(p, pts[i - 1])) : null;
      const b = i < pts.length - 1 ? norm(sub(pts[i + 1], p)) : null;
      const na = a && [-a[1], a[0]], nb = b && [-b[1], b[0]];
      let m;
      if (na && nb) { m = norm([na[0] + nb[0], na[1] + nb[1]]); const s = 1 / (m[0] * na[0] + m[1] * na[1]); m = [m[0] * s, m[1] * s]; }
      else m = na || nb;
      out.push([p[0] + m[0] * off, p[1] + m[1] * off]);
    }
    return out;
  }
  function sub(a, b) { return [a[0] - b[0], a[1] - b[1]]; }
  function norm(v) { const l = Math.hypot(v[0], v[1]) || 1; return [v[0] / l, v[1] / l]; }
  function measure(pts) { const cum = [0]; for (let i = 1; i < pts.length; i++) cum.push(cum[i - 1] + Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1])); return cum; }
  function sampleLine(pts, step) {
    const out = [];
    for (let i = 1; i < pts.length; i++) {
      const [x0, y0] = pts[i - 1], [x1, y1] = pts[i]; const L = Math.hypot(x1 - x0, y1 - y0); const n = Math.max(1, Math.ceil(L / step));
      for (let k = 0; k < n; k++) out.push([x0 + (x1 - x0) * k / n, y0 + (y1 - y0) * k / n]);
    }
    out.push(pts[pts.length - 1]);
    return out;
  }

  // Route a bus of k parallel traces starting at `start` heading `dir`
  function routeBus(start, dir, k, maxSegs, skipNear) {
    for (let segs = maxSegs; segs >= 1; segs--) {
      let p = start.slice(), d = dir;
      const center = [p.slice()];
      let first = true;
      for (let s = 0; s < segs; s++) {
        const diag = d % 2 === 1;
        const len = (diag ? ri(1, 4) : ri(first ? 2 : 3, 9)) * g;
        p = [p[0] + DIRS[d][0] * len, p[1] + DIRS[d][1] * len];
        center.push(p.slice());
        first = false;
        if (p[0] < -60 || p[0] > W + 60 || p[1] < -60 || p[1] > H + 60) break;
        d = (d + (rand() < 0.5 ? 1 : 7)) % 8;
      }
      const bus = [];
      let ok = true;
      for (let j = 0; j < k && ok; j++) {
        const off = (j - (k - 1) / 2) * sp;
        const pl = offsetPolyline(center, off);
        if (j % 2 === 1 && k > 1) { // stagger end vias
          const a = pl[pl.length - 2], b = pl[pl.length - 1], u = norm(sub(b, a));
          pl.push([b[0] + u[0] * 12, b[1] + u[1] * 12]);
        }
        const smp = sampleLine(pl, 5);
        for (let i = 0; i < smp.length; i++) { if (i < skipNear) continue; if (occHit(smp[i][0], smp[i][1], sp * 0.8)) { ok = false; break; } }
        bus.push({ pts: pl, smp });
      }
      if (!ok) continue;
      for (const l of bus) { l.smp.forEach(([x, y]) => occAdd(x, y)); l.cum = measure(l.pts); l.len = l.cum[l.cum.length - 1]; l.delay = rand() * 0.45; lines.push(l); }
      return true;
    }
    return false;
  }

  function build() {
    W = hero.clientWidth; H = hero.clientHeight;
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    cv.width = W * dpr; cv.height = H * dpr;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const small = W < 700;
    g = small ? 16 : 20; sp = small ? 8 : 10; lw = small ? 1.7 : 2.2;
    seed = 7 + Math.round(W / 50);
    occ = new Map(); lines = []; chips = []; parts = [];

    // Chips
    const nChips = small ? 2 : (W < 1100 ? 3 : 4);
    const x0 = small ? 0.08 : 0.6, y1 = small ? 0.5 : 0.92;
    let tries = 0;
    while (chips.length < nChips && tries++ < 200) {
      const s = Math.round((chips.length === 0 ? (small ? 90 : 130) : ri(small ? 56 : 70, small ? 80 : 110)) / sp) * sp;
      const x = Math.round((W * x0 + rand() * (W * (0.96 - x0) - s)) / g) * g;
      const y = Math.round((H * 0.08 + rand() * (H * (y1 - 0.08) - s)) / g) * g;
      if (chips.some(c => x < c.x + c.s + 150 && x + s + 150 > c.x && y < c.y + c.s + 150 && y + s + 150 > c.y)) continue;
      chips.push({ x, y, s, label: "U" + (chips.length + 1) });
    }
    chips.forEach(c => occRect(c.x, c.y, c.s, c.s, 10));

    // Buses out of each chip side
    chips.forEach((c, ci) => {
      const n = Math.floor(c.s / sp) - 1;
      c.pins = n;
      const sides = [[0, 6], [1, 0], [2, 2], [3, 4]]; // top(up), right, bottom(down), left
      sides.forEach(([side, dir]) => {
        const groups = ri(1, 2);
        let used = 0;
        for (let gi = 0; gi < groups; gi++) {
          const k = ri(2, Math.min(6, n - 2));
          const startPin = used + ri(0, Math.max(0, Math.floor((n - used - k) / (groups - gi)) - 1));
          if (startPin + k > n) break;
          used = startPin + k + 1;
          const mid = startPin + (k - 1) / 2 + 1;
          let start;
          if (side === 0) start = [c.x + mid * sp, c.y - 12];
          if (side === 1) start = [c.x + c.s + 12, c.y + mid * sp];
          if (side === 2) start = [c.x + mid * sp, c.y + c.s + 12];
          if (side === 3) start = [c.x - 12, c.y + mid * sp];
          // offsets run along the normal of dir; flip for sides where that reverses pin order (cosmetic only)
          routeBus(start, dir, k, ri(3, 7), 0);
        }
      });
    });

    // Free buses across the board
    const freeCount = Math.round((W * H) / (small ? 30000 : 22000));
    for (let i = 0; i < freeCount; i++) {
      const sx = Math.round((W * (small ? 0 : 0.42) + rand() * W * (small ? 1 : 0.62)) / g) * g;
      const sy = Math.round((rand() * H) / g) * g;
      if (occHit(sx, sy, 30)) continue;
      routeBus([sx, sy], ri(0, 3) * 2, ri(1, 4), ri(2, 6), 0);
    }

    // Small passives in open space
    const nParts = small ? 6 : 16;
    for (let i = 0, t = 0; i < nParts && t < 300; t++) {
      const x = W * (small ? 0.05 : 0.55) + rand() * W * (small ? 0.9 : 0.42), y = H * 0.06 + rand() * H * 0.88;
      const vert = rand() < 0.5;
      if (occHit(x, y, 26)) continue;
      const type = rand() < 0.5 ? "R" : "C";
      parts.push({ x, y, vert, label: type + ri(1, 48) });
      occRect(x - 14, y - 14, 28, 28, 0);
      i++;
    }

    samples = [];
    lines.forEach((l, li) => { for (let s = 0; s <= l.len; s += 14) samples.push([li, s, ...pointAt(l, s)]); });

    renderLayers();
    probeCv = document.createElement("canvas");
  }

  function pointAt(l, s) {
    const { pts, cum } = l;
    if (s <= 0) return pts[0];
    if (s >= l.len) return pts[pts.length - 1];
    let i = 1; while (cum[i] < s) i++;
    const t = (s - cum[i - 1]) / (cum[i] - cum[i - 1]);
    return [pts[i - 1][0] + (pts[i][0] - pts[i - 1][0]) * t, pts[i - 1][1] + (pts[i][1] - pts[i - 1][1]) * t];
  }
  function strokeRange(c, l, a, b) {
    a = Math.max(0, a); b = Math.min(l.len, b); if (b <= a) return;
    const { pts, cum } = l;
    c.beginPath();
    const p0 = pointAt(l, a); c.moveTo(p0[0], p0[1]);
    for (let i = 1; i < pts.length; i++) if (cum[i] > a && cum[i] < b) c.lineTo(pts[i][0], pts[i][1]);
    const p1 = pointAt(l, b); c.lineTo(p1[0], p1[1]);
    c.stroke();
  }
  function via(c, x, y, color) { c.beginPath(); c.arc(x, y, sp * 0.42, 0, Math.PI * 2); c.fillStyle = COL.mask; c.fill(); c.lineWidth = sp * 0.22; c.strokeStyle = color; c.stroke(); }

  function drawStatic(c, hi, alpha = 1) {
    c.globalAlpha = alpha;
    // chips
    chips.forEach((ch, i) => {
      if (!hi) {
        c.strokeStyle = COL.silk; c.lineWidth = 1;
        c.strokeRect(ch.x - 18, ch.y - 18, ch.s + 36, ch.s + 36);
        c.fillStyle = COL.silk; c.font = `600 ${Math.round(sp * 1.15)}px "IBM Plex Sans", sans-serif`;
        c.fillText(ch.label, ch.x - 18, ch.y - 24);
        c.beginPath(); c.arc(ch.x - 10, ch.y - 10, 2.2, 0, Math.PI * 2); c.fill();
      }
      c.fillStyle = hi ? COL.traceHi : COL.pad;
      for (let p = 1; p <= ch.pins; p++) {
        const o = p * sp;
        c.fillRect(ch.x + o - sp * 0.22, ch.y - 12, sp * 0.44, 10);
        c.fillRect(ch.x + o - sp * 0.22, ch.y + ch.s + 2, sp * 0.44, 10);
        c.fillRect(ch.x - 12, ch.y + o - sp * 0.22, 10, sp * 0.44);
        c.fillRect(ch.x + ch.s + 2, ch.y + o - sp * 0.22, 10, sp * 0.44);
      }
      if (!hi) {
        c.fillStyle = COL.chip; c.fillRect(ch.x, ch.y, ch.s, ch.s);
        c.fillStyle = "rgba(238,240,228,0.1)"; c.beginPath(); c.arc(ch.x + 10, ch.y + 10, 3, 0, Math.PI * 2); c.fill();
        if (i === 0) {
          c.fillStyle = "rgba(238,240,228,0.22)"; c.font = `600 ${Math.round(ch.s * 0.14)}px "Bricolage Grotesque", sans-serif`;
          c.textAlign = "center"; c.fillText("KD-2026", ch.x + ch.s / 2, ch.y + ch.s / 2 + ch.s * 0.05);
          c.font = `400 ${Math.round(ch.s * 0.08)}px "IBM Plex Sans", sans-serif`;
          c.fillText("ROBOTICS HW", ch.x + ch.s / 2, ch.y + ch.s / 2 + ch.s * 0.18); c.textAlign = "start";
        }
      }
    });
    // passives
    parts.forEach(p => {
      c.fillStyle = hi ? COL.traceHi : COL.pad;
      const [dx, dy] = p.vert ? [0, 7] : [7, 0];
      c.fillRect(p.x - dx - 4, p.y - dy - 4, 8, 8); c.fillRect(p.x + dx - 4, p.y + dy - 4, 8, 8);
      if (!hi) {
        c.strokeStyle = COL.silk; c.lineWidth = 1;
        p.vert ? c.strokeRect(p.x - 7, p.y - 14, 14, 28) : c.strokeRect(p.x - 14, p.y - 7, 28, 14);
        c.fillStyle = COL.silk; c.font = `500 ${Math.round(sp * 0.95)}px "IBM Plex Sans", sans-serif`;
        c.fillText(p.label, p.x + (p.vert ? 11 : -14), p.y + (p.vert ? 4 : -11));
      }
    });
    c.globalAlpha = 1;
  }
  function drawTraces(c, color, width, frac) {
    c.strokeStyle = color; c.lineWidth = width; c.lineCap = "round"; c.lineJoin = "round";
    lines.forEach(l => {
      const f = frac == null ? 1 : Math.min(1, Math.max(0, (frac - l.delay) / 0.55));
      if (f <= 0) return;
      strokeRange(c, l, 0, l.len * f);
      if (f >= 1) { const e = l.pts[l.pts.length - 1]; via(c, e[0], e[1], color); }
    });
  }
  function renderLayers() {
    let bx, rx;
    [baseCv, bx] = mkCanvas();
    bx.fillStyle = COL.mask; bx.fillRect(0, 0, W, H);
    drawStatic(bx, false); drawTraces(bx, COL.trace, lw);
    [brightCv, rx] = mkCanvas();
    drawStatic(rx, true); drawTraces(rx, COL.traceHi, lw + 0.4);
  }

  function spawnPulse(li, s, dirSign, speed) {
    const l = lines[li];
    pulses.push({ l, s: s == null ? (dirSign > 0 ? 0 : l.len) : s, dir: dirSign, speed: speed || (110 + rand() * 120), tail: 46 + rand() * 30 });
  }
  function frame(t) {
    rafId = 0;
    if (!visible) return;
    const dt = Math.min(0.05, (t - (last || t)) / 1000); last = t;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

    if (!introDone) {
      const f = reduced ? 10 : (t - introStart) / introDur;
      ctx.fillStyle = COL.mask; ctx.fillRect(0, 0, W, H);
      drawStatic(ctx, false, Math.min(1, f * 2));
      drawTraces(ctx, COL.trace, lw, f);
      if (f >= 1.0) introDone = true;
    } else {
      ctx.drawImage(baseCv, 0, 0, W, H);
    }

    // Probe: reveal the bright copper layer around the cursor
    if (mouse.on && introDone) {
      const R = 150, size = Math.ceil(R * 2 * dpr);
      if (probeCv.width !== size) { probeCv.width = size; probeCv.height = size; }
      const p = probeCv.getContext("2d");
      p.globalCompositeOperation = "source-over"; p.clearRect(0, 0, size, size);
      p.drawImage(brightCv, (mouse.x - R) * dpr, (mouse.y - R) * dpr, size, size, 0, 0, size, size);
      p.globalCompositeOperation = "destination-in";
      const gr = p.createRadialGradient(size / 2, size / 2, 0, size / 2, size / 2, size / 2);
      gr.addColorStop(0, "rgba(0,0,0,1)"); gr.addColorStop(0.55, "rgba(0,0,0,0.6)"); gr.addColorStop(1, "rgba(0,0,0,0)");
      p.fillStyle = gr; p.fillRect(0, 0, size, size);
      ctx.drawImage(probeCv, mouse.x - R, mouse.y - R, R * 2, R * 2);
      ctx.strokeStyle = "rgba(238,240,228,0.55)"; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.arc(mouse.x, mouse.y, 13, 0, Math.PI * 2); ctx.stroke();
      ctx.fillStyle = COL.traceHi; ctx.beginPath(); ctx.arc(mouse.x, mouse.y, 2.2, 0, Math.PI * 2); ctx.fill();
    }

    // Ambient signals
    if (introDone && !reduced && lines.length) {
      spawnAcc += dt;
      const target = W < 700 ? 7 : 14;
      while (spawnAcc > 0.22) { spawnAcc -= 0.22; if (pulses.length < target) spawnPulse(Math.floor(Math.random() * lines.length), null, Math.random() < 0.7 ? 1 : -1); }
    }

    // Pulses
    if (pulses.length) {
      ctx.lineCap = "round"; ctx.lineJoin = "round";
      ctx.globalCompositeOperation = "lighter";
      pulses = pulses.filter(pu => {
        pu.s += pu.speed * dt * pu.dir;
        const a = pu.dir > 0 ? pu.s - pu.tail : pu.s, b = pu.dir > 0 ? pu.s : pu.s + pu.tail;
        if (b < 0 || a > pu.l.len) {
          return false;
        }
        ctx.strokeStyle = "rgba(245,208,143,0.16)"; ctx.lineWidth = lw * 4.5; strokeRange(ctx, pu.l, a, b);
        ctx.strokeStyle = "rgba(255,226,170,0.9)"; ctx.lineWidth = lw + 0.6; strokeRange(ctx, pu.l, a, b);
        const head = pointAt(pu.l, Math.max(0, Math.min(pu.l.len, pu.s)));
        ctx.fillStyle = "rgba(255,240,205,0.95)"; ctx.beginPath(); ctx.arc(head[0], head[1], lw * 1.3, 0, Math.PI * 2); ctx.fill();
        return true;
      });
      ctx.globalCompositeOperation = "source-over";
    }

    // Click rings
    if (rings.length) {
      rings = rings.filter(r => {
        r.t += dt; const k = r.t / 0.7; if (k >= 1) return false;
        ctx.strokeStyle = `rgba(245,208,143,${0.6 * (1 - k)})`; ctx.lineWidth = 1.5;
        ctx.beginPath(); ctx.arc(r.x, r.y, 8 + k * 70, 0, Math.PI * 2); ctx.stroke();
        return true;
      });
    }

    rafId = requestAnimationFrame(frame);
  }
  function start() { if (!rafId && visible) { last = 0; rafId = requestAnimationFrame(frame); } }

  hero.addEventListener("pointermove", e => {
    if (e.pointerType !== "mouse") return;
    const r = cv.getBoundingClientRect(); mouse.x = e.clientX - r.left; mouse.y = e.clientY - r.top; mouse.on = true;
  });
  hero.addEventListener("pointerleave", () => { mouse.on = false; });
  hero.addEventListener("pointerdown", e => {
    if (e.target.closest("a, button")) return;
    const r = cv.getBoundingClientRect(); const x = e.clientX - r.left, y = e.clientY - r.top;
    rings.push({ x, y, t: 0 });
    const near = new Map();
    for (const [li, s, px, py] of samples) {
      const d = (px - x) ** 2 + (py - y) ** 2;
      if (d < 110 * 110 && (!near.has(li) || near.get(li)[1] > d)) near.set(li, [s, d]);
    }
    [...near.entries()].sort((a, b) => a[1][1] - b[1][1]).slice(0, 12).forEach(([li, [s]]) => {
      spawnPulse(li, s, 1, 240 + Math.random() * 80); spawnPulse(li, s, -1, 240 + Math.random() * 80);
    });
  });

  let lastW = 0, lastH = 0, rt;
  function sizeCheck() {
    const w = hero.clientWidth, h = hero.clientHeight;
    if (Math.abs(w - lastW) < 2 && Math.abs(h - lastH) < 120) return;
    lastW = w; lastH = h; build();
    introDone = true; // no replay on resize
  }
  window.addEventListener("resize", () => { clearTimeout(rt); rt = setTimeout(sizeCheck, 180); });
  new IntersectionObserver(([e]) => { visible = e.isIntersecting; if (visible) start(); }).observe(hero);
  document.addEventListener("visibilitychange", () => { visible = !document.hidden; if (visible) start(); });

  const boot = () => { lastW = hero.clientWidth; lastH = hero.clientHeight; build(); introStart = performance.now(); start(); };
  (document.fonts && document.fonts.ready ? Promise.race([document.fonts.ready, new Promise(r => setTimeout(r, 600))]) : Promise.resolve()).then(boot);

  /* ---------- Timeline trace ---------- */
  const tl = $("#timeline");
  const tlItems = $$(".tl-item", tl);
  let tlTick = false;
  const updateTimeline = () => {
    tlTick = false;
    const vh = window.innerHeight, r = tl.getBoundingClientRect(), line = vh * 0.62;
    const p = Math.min(1, Math.max(0, (line - r.top) / r.height));
    tl.style.setProperty("--p", p.toFixed(4));
    tlItems.forEach(li => li.classList.toggle("lit", li.getBoundingClientRect().top + 10 < line));
  };
  window.addEventListener("scroll", () => { if (!tlTick) { tlTick = true; requestAnimationFrame(updateTimeline); } }, { passive: true });
  updateTimeline();

  /* ---------- Videos: load and play only in view ---------- */
  const vids = $$("video[data-src]");
  if (reduced) vids.forEach(v => { v.controls = true; v.preload = "none"; v.src = v.dataset.src; });
  else {
    const vio = new IntersectionObserver(entries => entries.forEach(e => {
      const v = e.target;
      if (e.isIntersecting) { if (!v.src) v.src = v.dataset.src; v.play().catch(() => {}); }
      else v.pause();
    }), { rootMargin: "120px" });
    vids.forEach(v => vio.observe(v));
  }

  /* ---------- Project filters ---------- */
  const grid = $("#proj-grid");
  const cards = $$(".proj", grid);
  $$(".filters button").forEach(btn => btn.addEventListener("click", () => {
    const f = btn.dataset.filter;
    $$(".filters button").forEach(b => b.setAttribute("aria-pressed", String(b === btn)));
    cards.forEach(c => c.classList.add("leaving"));
    setTimeout(() => {
      grid.classList.toggle("is-filtered", f !== "all");
      cards.forEach(c => { c.hidden = !(f === "all" || c.dataset.cat === f); });
      requestAnimationFrame(() => requestAnimationFrame(() => cards.forEach(c => c.classList.remove("leaving"))));
    }, reduced ? 0 : 180);
  }));

  /* ---------- Project dialog ---------- */
  const modal = $("#modal");
  const mMedia = $("#modal-media"), mCtx = $("#modal-ctx"), mTitle = $("#modal-title"), mContent = $("#modal-content");
  $$(".proj-open").forEach(btn => btn.addEventListener("click", () => {
    const card = btn.closest(".proj");
    const media = $(".proj-media > *", card);
    mMedia.innerHTML = "";
    let el;
    if (media.tagName === "VIDEO") {
      el = document.createElement("video");
      Object.assign(el, { muted: true, loop: true, playsInline: true, poster: media.poster, src: media.dataset.src });
      if (reduced) el.controls = true; else el.autoplay = true;
    } else { el = media.cloneNode(); el.loading = "eager"; }
    mMedia.appendChild(el);
    mCtx.textContent = $(".proj-ctx", card).textContent;
    mTitle.textContent = $("h3", card).textContent;
    mContent.innerHTML = $(".proj-detail", card).innerHTML;
    modal.showModal();
    if (el.tagName === "VIDEO" && !reduced) el.play().catch(() => {});
  }));
  $("#modal-close").addEventListener("click", () => modal.close());
  modal.addEventListener("click", e => { if (e.target === modal) modal.close(); });
  modal.addEventListener("close", () => { mMedia.innerHTML = ""; });

  /* ---------- 3D card tilt (mouse only) ---------- */
  if (!reduced && window.matchMedia("(hover: hover) and (pointer: fine)").matches) {
    $$(".proj-open").forEach(card => {
      card.addEventListener("pointermove", e => {
        const r = card.getBoundingClientRect();
        const px = (e.clientX - r.left) / r.width, py = (e.clientY - r.top) / r.height;
        card.classList.add("tilting");
        card.style.transform = `perspective(1000px) rotateX(${(0.5 - py) * 7}deg) rotateY(${(px - 0.5) * 9}deg) translateZ(6px)`;
        card.style.setProperty("--gx", px * 100 + "%"); card.style.setProperty("--gy", py * 100 + "%");
      });
      card.addEventListener("pointerleave", () => { card.classList.remove("tilting"); card.style.transform = ""; });
    });
  }

  /* ---------- Scroll progress trace ---------- */
  const trace = $(".scroll-trace");
  let spT;
  const onSP = () => {
    const max = document.documentElement.scrollHeight - innerHeight;
    trace.style.setProperty("--sp", max > 0 ? (scrollY / max).toFixed(4) : 0);
    trace.style.setProperty("--sh", 1); clearTimeout(spT); spT = setTimeout(() => trace.style.setProperty("--sh", 0), 600);
  };
  addEventListener("scroll", onSP, { passive: true }); onSP();

  /* ---------- Boards in 3D: UI state (the 3D module listens for these events) ---------- */
  const boards = $("#boards");
  if (boards) {
    const state = { p: "opalin", v: "use" };
    boards.dataset.view = state.v; boards.dataset.layers = "1";
    const emit = (name, detail) => boards.dispatchEvent(new CustomEvent(name, { detail }));
    const tabs = $$('[role="tab"]', boards);
    const views = $$(".view-toggle button", boards);
    const selectTab = (t, focus) => {
      tabs.forEach(b => { const on = b === t; b.setAttribute("aria-selected", on); b.tabIndex = on ? 0 : -1; });
      $$(".panel", boards).forEach(p => { p.hidden = p.dataset.p !== t.dataset.p; });
      state.p = t.dataset.p; if (focus) t.focus();
      const hasLayers = t.dataset.layers === "1";
      boards.dataset.layers = hasLayers ? "1" : "0";
      if (!hasLayers && state.v === "layers") { state.v = "use"; boards.dataset.view = "use"; views.forEach(x => x.setAttribute("aria-pressed", x.dataset.v === "use")); }
      state.pending = undefined;
      resetLayers(); emit("boards:change", { ...state });
    };
    tabs.forEach((t, i) => {
      t.addEventListener("click", () => selectTab(t));
      t.addEventListener("keydown", e => {
        const d = e.key === "ArrowRight" ? 1 : e.key === "ArrowLeft" ? -1 : 0;
        if (d) { e.preventDefault(); selectTab(tabs[(i + d + tabs.length) % tabs.length], true); }
      });
    });
    views.forEach(b => b.addEventListener("click", () => {
      views.forEach(x => x.setAttribute("aria-pressed", x === b));
      state.v = b.dataset.v; boards.dataset.view = state.v;
      $("#explode").value = 100; resetLayers();
      emit("boards:change", { ...state });
    }));
    function resetLayers() { $$(".layer-list li", boards).forEach(li => li.classList.remove("on")); }
    $$(".layer-list li", boards).forEach(li => {
      const on = () => { $$(".layer-list li", li.parentElement).forEach(x => x.classList.toggle("on", x === li)); emit("boards:layer", { i: +li.dataset.l }); };
      li.addEventListener("mouseenter", on); li.addEventListener("click", on);
      li.tabIndex = 0; li.addEventListener("focus", on);
    });
    $$(".layer-list", boards).forEach(ol => ol.addEventListener("mouseleave", () => { resetLayers(); emit("boards:layer", { i: -1 }); }));
    $("#explode").addEventListener("input", e => emit("boards:explode", { e: e.target.value / 100 }));
    $$(".ctl", boards).forEach(b => b.addEventListener("click", () => {
      const act = b.dataset.act;
      if (["left", "straight", "right"].includes(act)) $$('.ctl[data-act="left"], .ctl[data-act="straight"], .ctl[data-act="right"]', boards).forEach(x => x.setAttribute("aria-pressed", x === b));
      if (act === "peek") scramble();
      if (act === "estop") {
        const on = b.getAttribute("aria-pressed") !== "true";
        b.setAttribute("aria-pressed", on); b.textContent = on ? "Release the E-stop" : "Hit the E-stop";
        emit("boards:act", { act, value: on }); return;
      }
      if (act === "adaptive") {
        const on = b.getAttribute("aria-pressed") !== "true";
        b.setAttribute("aria-pressed", on); emit("boards:act", { act, value: on }); return;
      }
      state.pending = act; state.pendingValue = undefined;
      emit("boards:act", { act });
    }));
    const thr = $('input[data-act="thr"]', boards), adBtn = $('.ctl[data-act="adaptive"]', boards);
    thr.addEventListener("input", () => { adBtn.setAttribute("aria-pressed", "false"); emit("boards:act", { act: "thr", value: thr.value / 100 }); });
    boards.addEventListener("boards:thr", e => { thr.value = Math.round(e.detail.v * 100); });
    $('input[data-act="wind"]', boards).addEventListener("input", e => emit("boards:act", { act: "wind", value: e.target.value / 100 }));
    // External sync: the 3D demo cycles the bike buttons while idle
    boards.addEventListener("boards:sync", e => $$('.ctl[data-act="left"], .ctl[data-act="straight"], .ctl[data-act="right"]', boards).forEach(x => x.setAttribute("aria-pressed", x.dataset.act === e.detail.act)));

    const out = $("#scramble");
    const lines = ["Access denied. This board is under NDA.", "Still under NDA. Nice try, though.", "Redacted. Ask me about the process instead."];
    let tries = 0, scrT;
    function scramble() {
      const target = lines[Math.min(tries++, lines.length - 1)];
      const glyphs = "▓▒░█#%&@$<>/\\01";
      if (reduced) { out.textContent = target; return; }
      let f = 0; clearInterval(scrT);
      scrT = setInterval(() => {
        f++;
        out.textContent = target.split("").map((ch, i) => ch === " " ? " " : i < f / 1.6 ? ch : glyphs[(Math.random() * glyphs.length) | 0]).join("");
        if (f / 1.6 > target.length) clearInterval(scrT);
      }, 28);
    }

    // Load three.js and the models only when the section gets close
    const io3d = new IntersectionObserver(([e]) => {
      if (!e.isIntersecting) return;
      io3d.disconnect();
      import("./boards3d.min.js").then(m => m.start(boards, { ...state })).catch(err => { console.warn(err); boards.classList.add("no3d"); });
    }, { rootMargin: "700px 0px" });
    io3d.observe(boards);
  }

  /* ---------- Oscilloscope in the contact section ---------- */
  const scv = $("#scope");
  if (scv) {
    const sx = scv.getContext("2d");
    const waves = ["sine", "square", "triangle", "PWM"];
    let wi = 0, freq = 3, amp = 0.55, tf = 3, ta = 0.55, phase = 0, sw = 0, shh = 0, sdpr = 1, scopeVis = false, sraf = 0, lastS = 0;
    const sizeScope = () => { sdpr = Math.min(devicePixelRatio || 1, 2); sw = scv.clientWidth; shh = scv.clientHeight; scv.width = sw * sdpr; scv.height = shh * sdpr; };
    const wave = (t) => {
      const s = Math.sin(t);
      if (waves[wi] === "square") return s >= 0 ? 1 : -1;
      if (waves[wi] === "triangle") return (2 / Math.PI) * Math.asin(s);
      if (waves[wi] === "PWM") { const duty = 0.5 + 0.35 * Math.sin(phase * 0.15); return ((t / (Math.PI * 2)) % 1 + 1) % 1 < duty ? 1 : -1; }
      return s;
    };
    const drawScope = (t) => {
      sraf = 0;
      const dt = Math.min(0.05, (t - (lastS || t)) / 1000); lastS = t;
      freq += (tf - freq) * 0.12; amp += (ta - amp) * 0.12;
      if (!reduced) phase += dt * 6;
      sx.setTransform(sdpr, 0, 0, sdpr, 0, 0);
      sx.fillStyle = "#031009"; sx.fillRect(0, 0, sw, shh);
      sx.strokeStyle = "rgba(226,180,106,0.09)"; sx.lineWidth = 1; sx.beginPath();
      for (let i = 1; i < 10; i++) { const x = Math.round(sw * i / 10) + 0.5; sx.moveTo(x, 0); sx.lineTo(x, shh); }
      for (let i = 1; i < 8; i++) { const y = Math.round(shh * i / 8) + 0.5; sx.moveTo(0, y); sx.lineTo(sw, y); }
      sx.stroke();
      sx.strokeStyle = "rgba(226,180,106,0.2)"; sx.beginPath(); sx.moveTo(0, shh / 2 + 0.5); sx.lineTo(sw, shh / 2 + 0.5); sx.moveTo(sw / 2 + 0.5, 0); sx.lineTo(sw / 2 + 0.5, shh); sx.stroke();
      const path = () => { sx.beginPath(); for (let x = 0; x <= sw; x += 1.5) { const y = shh / 2 - wave((x / sw) * freq * Math.PI * 2 - phase) * amp * shh * 0.4; x ? sx.lineTo(x, y) : sx.moveTo(x, y); } };
      sx.lineJoin = "round"; sx.lineCap = "round";
      path(); sx.strokeStyle = "rgba(245,208,143,0.18)"; sx.lineWidth = 7; sx.stroke();
      path(); sx.strokeStyle = "#f5d08f"; sx.lineWidth = 1.8; sx.stroke();
      sx.fillStyle = "rgba(238,240,228,0.75)"; sx.font = '500 12px "IBM Plex Sans", sans-serif';
      sx.fillText(`CH1  ${waves[wi]}`, 12, 20);
      const v = (amp * 4).toFixed(2), f = (freq * 0.4).toFixed(2);
      sx.textAlign = "right"; sx.fillText(`${f} kHz   ${v} Vpp`, sw - 12, 20); sx.textAlign = "start";
      sx.fillStyle = "rgba(226,180,106,0.85)"; sx.fillText("RUN", 12, shh - 12);
      if (scopeVis && !reduced) sraf = requestAnimationFrame(drawScope);
    };
    const kick = () => { if (!sraf) sraf = requestAnimationFrame(drawScope); };
    const tune = (cx, cy) => { const r = scv.getBoundingClientRect(); tf = 1 + Math.max(0, Math.min(1, (cx - r.left) / r.width)) * 9; ta = 0.15 + (1 - Math.max(0, Math.min(1, (cy - r.top) / r.height))) * 0.8; kick(); };
    $("#contact").addEventListener("pointermove", e => tune(e.clientX, e.clientY));
    scv.addEventListener("click", () => { wi = (wi + 1) % waves.length; kick(); });
    new IntersectionObserver(([e]) => { scopeVis = e.isIntersecting; if (scopeVis) { sizeScope(); kick(); } }).observe(scv);
    addEventListener("resize", () => { sizeScope(); kick(); });
  }

  /* ---------- Copy email ---------- */
  const copyBtn = $("#copy-email"), copyStatus = $(".copy-status");
  copyBtn.addEventListener("click", async () => {
    try { await navigator.clipboard.writeText(copyBtn.dataset.email); copyStatus.textContent = "Copied to clipboard"; }
    catch { copyStatus.textContent = "Couldn't copy. Select the address and copy it instead."; }
    clearTimeout(copyBtn._t); copyBtn._t = setTimeout(() => { copyStatus.textContent = ""; }, 2600);
  });
})();
