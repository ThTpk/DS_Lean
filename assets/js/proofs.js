// หน้าแบบฝึกหัดบท Proofs and Induction
(function () {
  const { Progress, renderMath, h, shuffle, renderChapterNav } = window.DS;
  const SECTIONS = window.PROOF_SECTIONS;
  const QUIZ = window.PROOF_QUIZ;

  const allIds = SECTIONS.flatMap((s) => s.exercises.map((e) => e.id));
  const content = document.getElementById("content");
  const toc = document.getElementById("toc");

  // ───────────── Parsons problem (เรียงบรรทัดบทพิสูจน์) ─────────────
  function buildParsons(ex, onSolved) {
    const rankOf = (pos) => {
      for (const g of ex.swap || []) if (g.includes(pos)) return Math.min(...g);
      return pos;
    };

    const items = [
      ...ex.lines.map((text, pos) => ({ text, ok: true, pos })),
      ...ex.distractors.map((d) => ({ text: d.text, ok: false, why: d.why }))
    ];
    for (const it of items) {
      it.el = h("div", { class: "block", role: "button", tabindex: "0" },
        h("span", { class: "block-text", html: it.text }),
        h("span", { class: "block-note" })
      );
      it.el.addEventListener("click", () => toggle(it));
      it.el.addEventListener("keydown", (e) => {
        if (e.target !== it.el) return;
        if (e.key === "Enter" || e.key === " ") { e.preventDefault(); toggle(it); return; }
        if (!answer.includes(it)) return;
        if (e.key === "ArrowUp") { e.preventDefault(); move(it, -1); }
        if (e.key === "ArrowDown") { e.preventDefault(); move(it, 1); }
      });
    }

    let pool = shuffle(items);
    let answer = [];

    const poolEl = h("div", { class: "block-list pool" });
    const ansEl = h("ol", { class: "block-list answer" });
    const feedback = h("div", { class: "feedback", role: "status", "aria-live": "polite" });

    function moveControls(it) {
      return h("span", { class: "block-ctrl" },
        h("button", { type: "button", title: "เลื่อนขึ้น", "aria-label": "เลื่อนขึ้น", onclick: (e) => { e.stopPropagation(); move(it, -1); } }, "▲"),
        h("button", { type: "button", title: "เลื่อนลง", "aria-label": "เลื่อนลง", onclick: (e) => { e.stopPropagation(); move(it, 1); } }, "▼")
      );
    }

    function draw() {
      poolEl.replaceChildren();
      ansEl.replaceChildren();
      if (!pool.length) poolEl.append(h("p", { class: "empty" }, "ใช้ครบทุกบรรทัดแล้ว"));
      for (const it of pool) {
        it.el.querySelector(".block-ctrl")?.remove();
        it.el.title = "คลิกเพื่อเพิ่มลงในบทพิสูจน์";
        poolEl.append(it.el);
      }
      if (!answer.length) ansEl.append(h("li", { class: "empty" }, "คลิกบรรทัดด้านซ้ายเพื่อเรียงบทพิสูจน์ที่นี่"));
      for (const it of answer) {
        if (!it.el.querySelector(".block-ctrl")) it.el.append(moveControls(it));
        it.el.title = "คลิกเพื่อนำออก · ใช้ปุ่ม ▲▼ หรือลูกศรเพื่อเลื่อนลำดับ";
        ansEl.append(h("li", {}, it.el));
      }
    }

    function clearMarks() {
      for (const it of items) {
        it.el.classList.remove("bad", "good", "misplaced");
        it.el.querySelector(".block-note").textContent = "";
      }
      feedback.className = "feedback";
      feedback.textContent = "";
    }

    function toggle(it) {
      clearMarks();
      if (answer.includes(it)) { answer = answer.filter((x) => x !== it); pool.push(it); }
      else { pool = pool.filter((x) => x !== it); answer.push(it); }
      draw();
      it.el.focus();
    }

    function move(it, d) {
      const i = answer.indexOf(it), j = i + d;
      if (i < 0 || j < 0 || j >= answer.length) return;
      clearMarks();
      [answer[i], answer[j]] = [answer[j], answer[i]];
      draw();
      it.el.focus();
    }

    function say(kind, msg) { feedback.className = "feedback " + kind; feedback.textContent = msg; }

    function check() {
      clearMarks();
      if (!answer.length) return say("warn", "ยังไม่ได้เลือกบรรทัดใดเลย");
      const bad = answer.filter((it) => !it.ok);
      if (bad.length) {
        for (const it of bad) {
          it.el.classList.add("bad");
          it.el.querySelector(".block-note").textContent = "✗ " + it.why;
        }
        return say("error", `มี ${bad.length} บรรทัดที่ไม่ควรอยู่ในบทพิสูจน์ — อ่านเหตุผลใต้บรรทัดสีแดง`);
      }
      const wrong = answer.findIndex((it, i) => rankOf(it.pos) !== rankOf(i));
      if (wrong >= 0) {
        const it = answer[wrong];
        for (let i = 0; i < wrong; i++) answer[i].el.classList.add("good");
        it.el.classList.add("misplaced");
        it.el.querySelector(".block-note").textContent = "ลำดับยังไม่ถูก: บรรทัดนี้ยังไม่ควรอยู่ตรงนี้";
        return say("error", `ถูกต้อง ${wrong} บรรทัดแรก แต่บรรทัดที่ ${wrong + 1} ยังไม่ใช่ขั้นตอนถัดไป`);
      }
      answer.forEach((it) => it.el.classList.add("good"));
      const missing = ex.lines.length - answer.length;
      if (missing > 0) return say("warn", `ถูกต้องจนถึงตอนนี้ ยังขาดอีก ${missing} บรรทัด`);
      say("success", "ถูกต้อง! บทพิสูจน์สมบูรณ์ ✓");
      onSolved();
    }

    function reset() {
      clearMarks();
      pool = shuffle(items);
      answer = [];
      draw();
    }

    draw();
    const wrap = h("div", { class: "parsons" },
      h("div", { class: "parsons-grid" },
        h("div", {}, h("div", { class: "col-label" }, "บรรทัดที่มีให้เลือก (บางบรรทัดเป็นตัวหลอก)"), poolEl),
        h("div", {}, h("div", { class: "col-label" }, "บทพิสูจน์ของคุณ"), ansEl)
      )
    );
    renderMath(wrap);
    return { el: wrap, feedback, check, reset };
  }

  // ───────────── การ์ดแบบฝึกหัด ─────────────
  function buildExercise(ex, idx) {
    const doneMark = h("span", { class: "done-mark", title: "ทำสำเร็จแล้ว" }, "✓");
    const card = h("article", { class: "ex", id: "ex-" + ex.id });
    const syncDone = () => card.classList.toggle("done", Progress.isDone(ex.id));

    const parsons = buildParsons(ex, () => Progress.set(ex.id, true));

    // คำใบ้
    let shownHints = 0;
    const hintList = h("ol", { class: "hints" });
    const hintBtn = h("button", { type: "button", class: "btn ghost" }, `คำใบ้ (0/${ex.hints.length})`);
    hintBtn.addEventListener("click", () => {
      if (shownHints >= ex.hints.length) return;
      const li = h("li", { html: ex.hints[shownHints++] });
      hintList.append(li);
      renderMath(li);
      hintBtn.textContent = `คำใบ้ (${shownHints}/${ex.hints.length})`;
      if (shownHints >= ex.hints.length) hintBtn.disabled = true;
    });

    // เฉลย
    const solution = h("div", { class: "solution", hidden: true },
      h("h4", {}, "เฉลย"),
      h("ol", {}, ex.lines.map((l) => h("li", { html: l }))),
      ex.note ? h("p", { class: "muted" }, ex.note) : null
    );
    renderMath(solution);
    const solBtn = h("button", { type: "button", class: "btn ghost" }, "ดูเฉลย");
    solBtn.addEventListener("click", () => {
      solution.hidden = !solution.hidden;
      solBtn.textContent = solution.hidden ? "ดูเฉลย" : "ซ่อนเฉลย";
    });

    // เขียนเอง
    const noteKey = "ds-note-" + ex.id;
    const ta = h("textarea", { rows: 7, placeholder: "เขียนบทพิสูจน์ของคุณที่นี่ (บันทึกอัตโนมัติในเบราว์เซอร์นี้)" });
    ta.value = localStorage.getItem(noteKey) || "";
    ta.addEventListener("input", () => localStorage.setItem(noteKey, ta.value));
    const freeWrite = h("details", { class: "freewrite" },
      h("summary", {}, "✍️ เขียนบทพิสูจน์ด้วยตนเอง + ตรวจด้วยเกณฑ์"),
      ta,
      h("div", { class: "rubric" },
        h("div", { class: "col-label" }, "ตรวจบทพิสูจน์ของตัวเองตามเกณฑ์:"),
        ex.rubric.map((r) => h("label", {}, h("input", { type: "checkbox" }), " " + r))
      )
    );

    card.append(
      h("header", { class: "ex-head" },
        h("span", { class: "ex-no" }, String(idx + 1)),
        h("h3", {}, ex.title),
        h("span", { class: "tag " + ex.source }, ex.source === "slide" ? "จากสไลด์" : "โจทย์เพิ่มเติม"),
        doneMark
      ),
      h("p", { class: "statement", html: ex.statement }),
      h("p", { class: "instruction" }, "เรียงบรรทัดให้เป็นบทพิสูจน์ที่ถูกต้อง: คลิกบรรทัดด้านซ้ายเพื่อเพิ่ม คลิกอีกครั้งเพื่อนำออก ใช้ ▲▼ เพื่อเลื่อนลำดับ"),
      parsons.el,
      h("div", { class: "actions" },
        h("button", { type: "button", class: "btn primary", onclick: parsons.check }, "ตรวจคำตอบ"),
        h("button", { type: "button", class: "btn ghost", onclick: parsons.reset }, "เริ่มใหม่"),
        hintBtn,
        solBtn
      ),
      parsons.feedback,
      hintList,
      solution,
      freeWrite
    );
    renderMath(card.querySelector(".statement"));
    syncDone();
    document.addEventListener("progress-change", syncDone);
    return card;
  }

  // ───────────── ตัวอย่าง (แสดงทีละขั้น) ─────────────
  function buildExample(exm) {
    let shown = 0;
    const list = h("ol", { class: "steps" });
    const items = exm.steps.map((s) => h("li", { html: s, hidden: true }));
    list.append(...items);
    const next = h("button", { type: "button", class: "btn ghost" }, "แสดงขั้นถัดไป");
    const all = h("button", { type: "button", class: "btn ghost" }, "แสดงทั้งหมด");
    const update = () => {
      items.forEach((li, i) => (li.hidden = i >= shown));
      next.disabled = all.disabled = shown >= items.length;
    };
    next.addEventListener("click", () => { shown++; update(); });
    all.addEventListener("click", () => { shown = items.length; update(); });
    update();
    const box = h("div", { class: "example" },
      h("div", { class: "box-label" }, "📘 " + exm.title),
      h("p", { class: "statement", html: exm.statement }),
      list,
      h("div", { class: "actions" }, next, all)
    );
    renderMath(box);
    return box;
  }

  // ───────────── หมวดวิธีพิสูจน์ ─────────────
  function buildSection(sec, i) {
    const el = h("section", { class: "method", id: sec.id, "data-section": sec.id },
      h("div", { class: "eyebrow" }, `3.${i + 1}`),
      h("h2", {}, sec.name, h("small", {}, sec.th)),
      h("div", { class: "idea" },
        h("p", {}, sec.idea),
        h("div", { class: "form", html: sec.form }),
        sec.warn ? h("p", { class: "warn", html: sec.warn }) : null,
        h("details", {},
          h("summary", {}, "โครงบทพิสูจน์ (template)"),
          h("ol", {}, sec.template.map((t) => h("li", {}, t)))
        )
      ),
      buildExample(sec.example),
      h("h3", { class: "ex-title" }, `แบบฝึกหัด (${sec.exercises.length} ข้อ)`),
      sec.exercises.map(buildExercise)
    );
    renderMath(el.querySelector(".idea"));
    return el;
  }

  // ───────────── แบบทดสอบเลือกวิธีพิสูจน์ ─────────────
  function buildQuiz() {
    const opts = SECTIONS.map((s) => ({ id: s.id, label: s.name }));
    const score = h("span", { class: "score" });
    const answered = new Map();
    const updateScore = () => {
      const correct = [...answered.values()].filter(Boolean).length;
      score.textContent = `ถูก ${correct} / ${QUIZ.length} (ตอบแล้ว ${answered.size})`;
    };

    const list = QUIZ.map((item, qi) => {
      const fb = h("div", { class: "feedback" });
      const btns = opts.map((o) => {
        const b = h("button", { type: "button", class: "opt" }, o.label);
        b.addEventListener("click", () => {
          if (answered.has(qi)) return;
          const ok = o.id === item.answer;
          answered.set(qi, ok);
          b.classList.add(ok ? "right" : "wrong");
          btns.forEach((x, k) => { x.disabled = true; if (opts[k].id === item.answer) x.classList.add("right"); });
          fb.className = "feedback " + (ok ? "success" : "error");
          fb.innerHTML = (ok ? "ถูกต้อง — " : "ยังไม่ใช่ — ") + item.why;
          renderMath(fb);
          updateScore();
        });
        return b;
      });
      return h("li", { class: "quiz-item" },
        h("p", { class: "statement", html: item.q }),
        h("div", { class: "opts" }, btns),
        fb
      );
    });

    const resetBtn = h("button", { type: "button", class: "btn ghost" }, "ทำใหม่");
    const el = h("section", { class: "method", id: "quiz", "data-section": "quiz" },
      h("div", { class: "eyebrow" }, "ทบทวน"),
      h("h2", {}, "เลือกวิธีพิสูจน์", h("small", {}, "แต่ละข้อความควรพิสูจน์ด้วยวิธีใดจึงเหมาะที่สุด")),
      h("div", { class: "quiz-bar" }, score, resetBtn),
      h("ol", { class: "quiz" }, list)
    );
    resetBtn.addEventListener("click", () => {
      el.replaceWith(buildQuiz());
      show("quiz");
    });
    updateScore();
    renderMath(el);
    return el;
  }

  // ───────────── สารบัญ / การนำทาง ─────────────
  function buildToc() {
    const overall = h("div", { class: "overall" });
    const links = SECTIONS.map((s, i) => {
      const count = h("span", { class: "count" });
      const a = h("a", { href: "#" + s.id, "data-target": s.id },
        h("span", {}, `3.${i + 1} ${s.name}`), count);
      a._count = count; a._ids = s.exercises.map((e) => e.id);
      return a;
    });
    const quizLink = h("a", { href: "#quiz", "data-target": "quiz" }, h("span", {}, "แบบทดสอบ: เลือกวิธีพิสูจน์"));
    const defs = h("details", { class: "defs" },
      h("summary", {}, "นิยามที่ใช้บ่อย"),
      h("dl", {}, window.PROOF_DEFS.flatMap((d) => [h("dt", {}, d.term), h("dd", { html: d.def })]))
    );
    renderMath(defs);
    const resetAll = h("button", { type: "button", class: "btn ghost small" }, "ล้างความคืบหน้าทั้งหมด");
    resetAll.addEventListener("click", () => {
      if (confirm("ล้างความคืบหน้าและบันทึกที่เขียนไว้ทั้งหมดในบทนี้?")) Progress.reset();
    });

    const refresh = () => {
      const done = Progress.count(allIds);
      overall.replaceChildren(
        h("div", { class: "overall-text" }, `ทำสำเร็จ ${done} / ${allIds.length} ข้อ`),
        h("div", { class: "bar" }, h("span", { style: `width:${(100 * done) / allIds.length}%` }))
      );
      for (const a of links) {
        const n = Progress.count(a._ids);
        a._count.textContent = `${n}/${a._ids.length}`;
        a.classList.toggle("complete", n === a._ids.length);
      }
    };
    document.addEventListener("progress-change", refresh);
    refresh();
    toc.append(
      h("div", { class: "toc-title" }, "บทที่ 3 · Proofs and Induction"),
      overall,
      h("nav", { class: "toc-links" }, links, quizLink),
      defs,
      resetAll
    );
  }

  function show(id) {
    const valid = [...SECTIONS.map((s) => s.id), "quiz"];
    if (!valid.includes(id)) id = SECTIONS[0].id;
    document.querySelectorAll("[data-section]").forEach((s) => (s.hidden = s.dataset.section !== id));
    toc.querySelectorAll("a[data-target]").forEach((a) => a.classList.toggle("active", a.dataset.target === id));
    const idx = valid.indexOf(id);
    pager.replaceChildren(
      idx > 0 ? h("a", { class: "btn ghost", href: "#" + valid[idx - 1] }, "← ก่อนหน้า") : h("span"),
      idx < valid.length - 1 ? h("a", { class: "btn primary", href: "#" + valid[idx + 1] }, "ถัดไป →") : h("span")
    );
  }

  const pager = h("div", { class: "pager" });

  function init() {
    renderChapterNav("proofs");
    buildToc();
    SECTIONS.forEach((s, i) => content.append(buildSection(s, i)));
    content.append(buildQuiz(), pager);
    const route = () => { show(location.hash.slice(1)); window.scrollTo({ top: 0 }); };
    window.addEventListener("hashchange", route);
    show(location.hash.slice(1));
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init);
  else init();
})();
