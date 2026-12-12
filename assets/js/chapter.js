// ตัวแสดงผลหน้าแบบฝึกหัดของแต่ละบท — เขียนบทพิสูจน์ด้วย Lean 4 แล้วตรวจที่ Lean 4 Web
// หน้า HTML ระบุบทด้วย <body data-chapter="..."> และโหลดไฟล์ข้อมูลที่ลงทะเบียนไว้ใน window.CHAPTER_DATA
(function () {
  const { Progress, renderMath, h, renderChapterNav } = window.DS;
  const C = window.CHAPTER_DATA[document.body.dataset.chapter];
  const SECTIONS = C.sections;
  const QUIZ = C.quiz;
  const PRELUDES = C.preludes || {};
  const WARMUP = C.warmup;
  const INTRO = C.intro || {};
  const TUTORIAL = C.tutorial || null;

  const allIds = [WARMUP.id, ...SECTIONS.flatMap((s) => s.exercises.map((e) => e.id))];
  const content = document.getElementById("content");
  const toc = document.getElementById("toc");

  // ───────────── ประกอบโค้ด Lean ─────────────
  function leanFile(item, body) {
    const parts = ["import Mathlib"];
    for (const p of item.prelude || []) parts.push(PRELUDES[p]);
    parts.push((item.title ? `/-- ${item.title} -/\n` : "") + body);
    return parts.join("\n\n") + "\n";
  }
  const problemCode = (ex) => leanFile(ex, ex.lean);
  const solutionCode = (ex) => leanFile(ex, ex.lean.replace(/^\s*sorry\s*$/m, ex.solution));
  const leanUrl = (code) => window.LEAN_WEB + "#code=" + encodeURIComponent(code);
  const norm = (s) => s.replace(/--.*$/gm, "").replace(/\s+/g, " ").trim();
  const header = (ex) => norm(ex.lean.slice(0, ex.lean.indexOf(":= by") + 5));

  function codeBlock(code) {
    return h("pre", { class: "code" }, h("code", {}, code));
  }

  function copyButton(getText, label = "คัดลอกโค้ด") {
    const b = h("button", { type: "button", class: "btn ghost" }, label);
    b.addEventListener("click", async () => {
      try {
        await navigator.clipboard.writeText(getText());
        b.textContent = "คัดลอกแล้ว ✓";
      } catch {
        b.textContent = "คัดลอกไม่สำเร็จ";
      }
      setTimeout(() => (b.textContent = label), 1500);
    });
    return b;
  }

  function openButton(getCode, label = "เปิดใน Lean 4 Web ↗", cls = "btn primary") {
    const a = h("a", { class: cls, target: "_blank", rel: "noopener" }, label);
    a.addEventListener("click", () => { a.href = leanUrl(getCode()); });
    a.href = leanUrl(getCode());
    return a;
  }

  // ตรวจโค้ดที่นักศึกษาวางกลับมา (ตรวจเบื้องต้นเท่านั้น — ตัวตรวจจริงคือ Lean)
  function checkSubmission(ex, code) {
    if (!code.trim()) return "ยังไม่ได้วางโค้ด";
    const noComments = code.replace(/\/-[\s\S]*?-\//g, "").replace(/--.*$/gm, "");
    if (/\bsorry\b/.test(noComments)) return "ยังมี sorry อยู่ในโค้ด — Lean ยังไม่ถือว่าพิสูจน์เสร็จ";
    if (/\badmit\b/.test(noComments)) return "ห้ามใช้ admit";
    if (/\baxiom\b/.test(noComments)) return "ห้ามประกาศ axiom เพิ่ม";
    if (!norm(code).includes(header(ex))) return "บรรทัดโจทย์ (theorem …) ถูกแก้ไข — ต้องคงโจทย์ไว้ตามเดิม";
    return null;
  }

  // ───────────── ปุ่มคำใบ้ทีละข้อ ─────────────
  function hintButton(label, hints, list) {
    let shown = 0;
    const b = h("button", { type: "button", class: "btn ghost" }, `${label} (0/${hints.length})`);
    b.addEventListener("click", () => {
      if (shown >= hints.length) return;
      const li = h("li", { html: hints[shown++] });
      list.append(li);
      renderMath(li);
      b.textContent = `${label} (${shown}/${hints.length})`;
      if (shown >= hints.length) b.disabled = true;
    });
    if (!hints.length) b.hidden = true;
    return b;
  }

  // ───────────── การ์ดแบบฝึกหัด ─────────────
  function buildExercise(ex, idx) {
    const card = h("article", { class: "ex", id: "ex-" + ex.id });
    const syncDone = () => card.classList.toggle("done", Progress.isDone(ex.id));

    const preludeNames = (ex.prelude || []).map((p) => (C.preludeNames || {})[p] || p);
    const fullCode = h("details", { class: "fullcode" },
      h("summary", {}, "ดูโค้ดทั้งไฟล์" + (preludeNames.length ? " (รวมนิยาม: " + preludeNames.join(", ") + ")" : "")),
      codeBlock(problemCode(ex))
    );

    // คำใบ้
    const mathHints = h("ol", { class: "hints" });
    const leanHints = h("ol", { class: "hints lean" });

    // แนวคิดบนกระดาษ
    const paper = h("details", { class: "paper" },
      h("summary", {}, "แนวคิดบทพิสูจน์บนกระดาษ"),
      h("ol", {}, ex.paper.map((l) => h("li", { html: l })))
    );
    renderMath(paper);

    // เฉลย
    let solution = null, solBtn = null;
    if (window.SHOW_LEAN_SOLUTIONS && ex.solution) {
      solution = h("div", { class: "solution", hidden: true },
        h("h4", {}, "เฉลย Lean"),
        codeBlock(solutionCode(ex)),
        h("div", { class: "actions" }, openButton(() => solutionCode(ex), "เปิดเฉลยใน Lean 4 Web ↗", "btn ghost")),
        ex.note ? h("p", { class: "muted" }, ex.note) : null
      );
      solBtn = h("button", { type: "button", class: "btn ghost" }, "ดูเฉลย");
      solBtn.addEventListener("click", () => {
        solution.hidden = !solution.hidden;
        solBtn.textContent = solution.hidden ? "ดูเฉลย" : "ซ่อนเฉลย";
      });
    }

    // ส่งงาน
    const noteKey = "ds-note-" + ex.id;
    const ta = h("textarea", { rows: 8, spellcheck: "false", placeholder: "เมื่อ Lean ตรวจผ่านแล้ว (ไม่มีข้อผิดพลาดและไม่มีคำเตือน sorry) ให้คัดลอกโค้ดทั้งไฟล์จาก Lean 4 Web มาวางที่นี่" });
    ta.value = localStorage.getItem(noteKey) || "";
    ta.addEventListener("input", () => localStorage.setItem(noteKey, ta.value));
    const submitFb = h("div", { class: "feedback", role: "status", "aria-live": "polite" });
    const submitBtn = h("button", { type: "button", class: "btn primary" }, "บันทึกว่าผ่านแล้ว");
    submitBtn.addEventListener("click", () => {
      const err = checkSubmission(ex, ta.value);
      if (err) { submitFb.className = "feedback error"; submitFb.textContent = err; return; }
      Progress.set(ex.id, true);
      submitFb.className = "feedback success";
      submitFb.textContent = "บันทึกแล้ว ✓ (ตรวจเบื้องต้นว่าไม่มี sorry และโจทย์ไม่ถูกแก้ — ผลตรวจจริงคือสิ่งที่ Lean แสดง)";
    });
    const submit = h("div", { class: "submit" },
      h("div", { class: "col-label" }, "ส่งคำตอบ"),
      ta,
      h("div", { class: "actions" },
        submitBtn,
        openButton(() => ta.value || problemCode(ex), "เปิดโค้ดที่วางไว้ใน Lean ↗", "btn ghost")
      ),
      submitFb
    );

    card.append(
      h("header", { class: "ex-head" },
        h("span", { class: "ex-no" }, String(idx + 1)),
        h("h3", {}, ex.title),
        h("span", { class: "tag " + ex.source }, ex.source === "slide" ? "จากสไลด์" : "โจทย์เพิ่มเติม"),
        h("span", { class: "done-mark", title: "ทำสำเร็จแล้ว" }, "✓")
      ),
      h("p", { class: "statement", html: ex.statement }),
      h("div", { class: "col-label" }, "โจทย์ใน Lean — แทนที่ sorry ด้วยบทพิสูจน์"),
      codeBlock(ex.lean),
      fullCode,
      h("div", { class: "actions" },
        openButton(() => problemCode(ex)),
        copyButton(() => problemCode(ex)),
        hintButton("คำใบ้คณิตศาสตร์", ex.hints, mathHints),
        hintButton("คำใบ้ Lean", ex.leanHints, leanHints),
        solBtn
      ),
      mathHints,
      leanHints,
      paper,
      solution,
      submit
    );
    renderMath(card.querySelector(".statement"));
    syncDone();
    document.addEventListener("progress-change", syncDone);
    return card;
  }

  // ───────────── ตัวอย่าง ─────────────
  function buildExample(exm) {
    let shown = 0;
    const items = exm.paper.map((s) => h("li", { html: s, hidden: true }));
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
      h("div", { class: "example-grid" },
        h("div", {},
          h("div", { class: "col-label" }, "บนกระดาษ"),
          h("ol", { class: "steps" }, items),
          h("div", { class: "actions" }, next, all)
        ),
        h("div", {},
          h("div", { class: "col-label" }, "ใน Lean"),
          codeBlock(exm.lean),
          h("div", { class: "actions" }, openButton(() => leanFile(exm, exm.lean), "ลองรันใน Lean 4 Web ↗", "btn ghost"))
        )
      )
    );
    renderMath(box);
    return box;
  }

  // ───────────── หมวดวิธีพิสูจน์ ─────────────
  function buildSection(sec, i) {
    const el = h("section", { class: "method", id: sec.id, "data-section": sec.id },
      h("div", { class: "eyebrow" }, `${C.no}.${i + 1}`),
      h("h2", {}, sec.name, h("small", {}, sec.th)),
      h("div", { class: "idea" },
        h("p", {}, sec.idea),
        h("div", { class: "form", html: sec.form }),
        sec.warn ? h("p", { class: "warn", html: sec.warn }) : null,
        h("p", { class: "lean-pattern" }, h("b", {}, "รูปแบบใน Lean: "), h("code", {}, sec.leanPattern))
      ),
      buildExample(sec.example),
      h("h3", { class: "ex-title" }, `แบบฝึกหัด (${sec.exercises.length} ข้อ)`),
      sec.exercises.map(buildExercise)
    );
    renderMath(el.querySelector(".idea"));
    return el;
  }

  // ───────────── เริ่มต้นกับ Lean ─────────────
  function buildLeanIntro() {
    const symbols = [
      ["\\to", "→"], ["\\and", "∧"], ["\\or", "∨"], ["\\neg", "¬"], ["\\ex", "∃"], ["\\forall", "∀"],
      ["\\le", "≤"], ["\\ge", "≥"], ["\\ne", "≠"], ["\\mid", "∣"], ["\\<", "⟨"], ["\\>", "⟩"],
      ["\\Z", "ℤ"], ["\\N", "ℕ"], ["\\R", "ℝ"], ["\\sum", "∑"], ["\\l", "←"], ["\\|-", "⊢"]
    ];
    const el = h("section", { class: "method", id: "lean", "data-section": "lean" },
      h("div", { class: "eyebrow" }, "เริ่มต้น"),
      h("h2", {}, INTRO.title || "เขียนบทพิสูจน์ด้วย Lean 4", h("small", {}, INTRO.subtitle || "ให้คอมพิวเตอร์ตรวจว่าบทพิสูจน์ถูกต้องทุกขั้น")),
      h("div", { class: "idea" },
        INTRO.lead ? h("p", { html: INTRO.lead }) : null,
        h("ol", { class: "howto" },
          h("li", { html: "กดปุ่ม <b>เปิดใน Lean 4 Web</b> โค้ดโจทย์จะเปิดที่ <a href=\"https://live.lean-lang.org/\" target=\"_blank\" rel=\"noopener\">live.lean-lang.org</a> ในแท็บใหม่ (ครั้งแรกต้องรอโหลด Mathlib สักครู่)" }),
          h("li", { html: "แทนที่ <code>sorry</code> ด้วยบทพิสูจน์ทีละบรรทัด คลิกที่แต่ละบรรทัดเพื่อดู <b>เป้าหมาย (goal)</b> และสมมติฐานในแผง Infoview ด้านขวา" }),
          h("li", { html: "<b>ผ่าน</b> เมื่อไม่มีขีดเส้นใต้สีแดง ไม่มีข้อความ error และไม่มีคำเตือน <code>declaration uses 'sorry'</code> — ห้ามแก้บรรทัดโจทย์ <code>theorem …</code>" }),
          h("li", { html: "คัดลอกโค้ดทั้งไฟล์กลับมาวางในช่อง <b>ส่งคำตอบ</b> แล้วกด <b>บันทึกว่าผ่านแล้ว</b>" })
        ),
        h("p", { class: "muted" }, "ถ้าลิงก์เปิดโค้ดไม่ขึ้น ให้กด “คัดลอกโค้ด” แล้ววางในเว็บ Lean เอง")
      ),
      h("h3", { class: "ex-title" }, "พิมพ์สัญลักษณ์ใน Lean"),
      h("div", { class: "symbols" }, (INTRO.symbols || symbols).map(([k, v]) => h("span", { class: "sym" }, h("code", {}, k), " → ", h("b", {}, v)))),
      h("h3", { class: "ex-title" }, INTRO.tacticsTitle || "คำสั่ง (tactic) ที่ใช้บ่อย"),
      h("div", { class: "table-wrap" },
        h("table", { class: "tactics" },
          h("thead", {}, h("tr", {}, h("th", {}, "Tactic"), h("th", {}, "ทำอะไร"), h("th", {}, "เทียบกับบทพิสูจน์บนกระดาษ"))),
          h("tbody", {}, C.tactics.map(([t, d, p]) => h("tr", {}, h("td", {}, h("code", {}, t)), h("td", {}, d), h("td", {}, p))))
        )
      ),
      INTRO.after ? h("div", { class: "idea", html: INTRO.after }) : null,
      h("h3", { class: "ex-title" }, "แบบฝึกอุ่นเครื่อง"),
      buildExercise(WARMUP, 0)
    );
    return el;
  }

  // ───────────── ฝึกใช้ Lean ทีละขั้น (tutorial) ─────────────
  // C.tutorial = { vocab: [[รูปแบบใน Lean, ความหมาย, ตัวอย่าง]], items: [{ title, statement, paper, prelude, header, setup, steps: [{ code, explain, goal }] }] }
  // โค้ดเต็มของแต่ละตัวอย่าง = header + ทุก step (เยื้อง 2 ช่อง)
  const indent = (code) => code.split("\n").map((l) => "  " + l).join("\n");
  const tutorialCode = (t) => t.header + "\n" + t.steps.map((st) => indent(st.code)).join("\n");

  const PROCEDURE = [
    "<b>อ่านโจทย์แล้วแยกส่วน</b> — อะไรคือ <b>ตัวแปร</b> (เช่น <code>(n : ℕ)</code>), อะไรคือ <b>สมมติฐาน</b> (เช่น <code>(h : n ∣ 6)</code>) และอะไรคือ <b>เป้าหมาย</b> (ข้อความหลัง <code>:</code> ตัวสุดท้าย)",
    "<b>เขียนบทพิสูจน์บนกระดาษก่อน</b> — Lean ไม่ได้คิดแทน แต่ตรวจว่าทุกขั้นที่เราคิดถูกต้อง",
    "<b>เปิดโค้ดใน Lean 4 Web</b> แล้วคลิกหลัง <code>by</code> — แผง Infoview จะแสดงสถานะ: สมมติฐานอยู่เหนือเส้น และเป้าหมายอยู่หลัง <code>⊢</code>",
    "<b>แปลงแต่ละขั้นบนกระดาษเป็น tactic หนึ่งบรรทัด</b> — ดูรูปของเป้าหมายเพื่อเลือกคำสั่ง: <code>∀</code>/<code>→</code> ใช้ <code>intro</code>, <code>∃</code> ใช้ <code>use</code>, <code>∧</code> ใช้ <code>constructor</code>, สมมติฐาน <code>∃</code>/<code>∧</code> แยกด้วย <code>obtain</code>, การคำนวณใช้ <code>ring</code> / <code>omega</code> / <code>norm_num</code> / <code>linarith</code>",
    "<b>ตรวจเป้าหมายหลังทุกบรรทัด</b> — ถ้าเป้าหมายไม่เป็นอย่างที่คิด ให้ย้อนดูบรรทัดก่อนหน้า ไม่ต้องเขียนทั้งหมดทีเดียว",
    "<b>เสร็จเมื่อขึ้น No goals</b> ไม่มีเส้นใต้สีแดง และไม่มีคำเตือน <code>sorry</code>"
  ];

  function buildTutorialItem(t, i) {
    const rows = [
      h("tr", {},
        h("td", { class: "num" }, "0"),
        h("td", {}, h("code", {}, t.header)),
        h("td", { html: t.setup }),
        h("td", {}, h("pre", { class: "goal" }, t.start))
      ),
      ...t.steps.map((st, k) => h("tr", {},
        h("td", { class: "num" }, String(k + 1)),
        h("td", {}, h("code", {}, st.code)),
        h("td", { html: st.explain }),
        h("td", {}, h("pre", { class: "goal" + (st.goal === "No goals" ? " done" : "") }, st.goal))
      ))
    ];
    const box = h("div", { class: "example tutorial" },
      h("div", { class: "box-label" }, `🧭 ตัวอย่างที่ ${i + 1}: ${t.title}`),
      h("p", { class: "statement", html: t.statement }),
      t.covers ? h("p", { class: "muted small" }, "ฝึก: " + t.covers) : null,
      h("div", { class: "col-label" }, "① บทพิสูจน์บนกระดาษ"),
      h("ol", { class: "steps" }, t.paper.map((p) => h("li", { html: p }))),
      h("div", { class: "col-label" }, "② แปลงเป็น Lean ทีละขั้น (คอลัมน์ขวาคือสิ่งที่ Infoview แสดงหลังรันบรรทัดนั้น)"),
      h("div", { class: "table-wrap" },
        h("table", { class: "tactics steps-table" },
          h("thead", {}, h("tr", {}, h("th", {}, "#"), h("th", {}, "โค้ด"), h("th", {}, "ทำอะไร / เทียบกับกระดาษ"), h("th", {}, "สถานะหลังขั้นนี้"))),
          h("tbody", {}, rows)
        )
      ),
      h("div", { class: "col-label" }, "③ โค้ดเต็ม"),
      codeBlock(tutorialCode(t)),
      h("div", { class: "actions" },
        openButton(() => leanFile(t, tutorialCode(t)), "ลองรันใน Lean 4 Web ↗", "btn ghost"),
        copyButton(() => leanFile(t, tutorialCode(t)))
      )
    );
    renderMath(box);
    return box;
  }

  function buildTutorial() {
    const el = h("section", { class: "method", id: "tutorial", "data-section": "tutorial" },
      h("div", { class: "eyebrow" }, "Tutorial"),
      h("h2", {}, "ฝึกใช้ Lean ทีละขั้น", h("small", {}, TUTORIAL.subtitle || "ตัวแปร operation และขั้นตอนการพิสูจน์ที่ใช้ในบทนี้")),
      h("div", { class: "idea" },
        h("p", {}, h("b", {}, "ขั้นตอนการพิสูจน์ด้วย Lean (ใช้ได้กับทุกข้อ)")),
        h("ol", { class: "howto" }, PROCEDURE.map((p) => h("li", { html: p })))
      ),
      h("h3", { class: "ex-title" }, "ตัวแปรและ operation ที่ใช้ในบทนี้"),
      h("div", { class: "table-wrap" },
        h("table", { class: "tactics" },
          h("thead", {}, h("tr", {}, h("th", {}, "เขียนใน Lean"), h("th", {}, "ความหมาย"), h("th", {}, "ตัวอย่าง / วิธีพิมพ์"))),
          h("tbody", {}, TUTORIAL.vocab.map(([a, b, c]) => h("tr", {}, h("td", {}, h("code", {}, a)), h("td", { html: b }), h("td", { html: c }))))
        )
      ),
      h("h3", { class: "ex-title" }, `ตัวอย่างพร้อมขั้นตอน (${TUTORIAL.items.length} ตัวอย่าง)`),
      TUTORIAL.items.map(buildTutorialItem)
    );
    renderMath(el.querySelector(".table-wrap"));
    return el;
  }

  // ───────────── แบบทดสอบท้ายบท ─────────────
  // ตัวเลือกกลางของบท = ชื่อหมวด (เช่น เลือกวิธีพิสูจน์) หรือแต่ละข้อกำหนด options เองได้
  function buildQuiz() {
    const sectionOpts = SECTIONS.map((s) => ({ id: s.id, label: s.name }));
    const score = h("span", { class: "score" });
    const answered = new Map();
    const updateScore = () => {
      const correct = [...answered.values()].filter(Boolean).length;
      score.textContent = `ถูก ${correct} / ${QUIZ.length} (ตอบแล้ว ${answered.size})`;
    };
    const list = QUIZ.map((item, qi) => {
      const opts = item.options ? item.options.map((label, i) => ({ id: i, label })) : sectionOpts;
      const fb = h("div", { class: "feedback" });
      const btns = opts.map((o) => {
        const b = h("button", { type: "button", class: "opt", html: o.label });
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
      return h("li", { class: "quiz-item" }, h("p", { class: "statement", html: item.q }), h("div", { class: "opts" }, btns), fb);
    });
    const resetBtn = h("button", { type: "button", class: "btn ghost" }, "ทำใหม่");
    const el = h("section", { class: "method", id: "quiz", "data-section": "quiz" },
      h("div", { class: "eyebrow" }, "ทบทวน"),
      h("h2", {}, C.quizTitle, h("small", {}, C.quizSubtitle)),
      h("div", { class: "quiz-bar" }, score, resetBtn),
      h("ol", { class: "quiz" }, list)
    );
    resetBtn.addEventListener("click", () => { el.replaceWith(buildQuiz()); show("quiz"); });
    updateScore();
    renderMath(el);
    return el;
  }

  // ───────────── สารบัญ / การนำทาง ─────────────
  const ORDER = ["lean", ...(TUTORIAL ? ["tutorial"] : []), ...SECTIONS.map((s) => s.id), "quiz"];

  function buildToc() {
    const overall = h("div", { class: "overall" });
    const groups = [
      { id: "lean", label: "เริ่มต้นกับ Lean", ids: [WARMUP.id] },
      ...(TUTORIAL ? [{ id: "tutorial", label: "ฝึกใช้ Lean ทีละขั้น", ids: [] }] : []),
      ...SECTIONS.map((s, i) => ({ id: s.id, label: `${C.no}.${i + 1} ${s.name}`, ids: s.exercises.map((e) => e.id) })),
      { id: "quiz", label: "แบบทดสอบ: " + C.quizTitle, ids: [] }
    ];
    const links = groups.map((g) => {
      const count = h("span", { class: "count" });
      const a = h("a", { href: "#" + g.id, "data-target": g.id }, h("span", {}, g.label), count);
      a._count = count; a._ids = g.ids;
      return a;
    });
    const defs = h("details", { class: "defs" },
      h("summary", {}, "นิยามที่ใช้บ่อย"),
      h("dl", {}, C.defs.flatMap((d) => [h("dt", {}, d.term), h("dd", { html: d.def })]))
    );
    renderMath(defs);
    const resetAll = h("button", { type: "button", class: "btn ghost small" }, "ล้างความคืบหน้าทั้งหมด");
    resetAll.addEventListener("click", () => {
      if (confirm("ล้างความคืบหน้าและโค้ดที่วางไว้ทั้งหมดในบทนี้?")) { Progress.reset(allIds); location.reload(); }
    });
    const refresh = () => {
      const done = Progress.count(allIds);
      overall.replaceChildren(
        h("div", { class: "overall-text" }, `ผ่านแล้ว ${done} / ${allIds.length} ข้อ`),
        h("div", { class: "bar" }, h("span", { style: `width:${(100 * done) / allIds.length}%` }))
      );
      for (const a of links) {
        if (!a._ids.length) continue;
        const n = Progress.count(a._ids);
        a._count.textContent = `${n}/${a._ids.length}`;
        a.classList.toggle("complete", n === a._ids.length);
      }
    };
    document.addEventListener("progress-change", refresh);
    refresh();
    toc.append(
      h("div", { class: "toc-title" }, `บทที่ ${C.no} · ${C.title}`),
      overall,
      h("nav", { class: "toc-links" }, links),
      defs,
      resetAll
    );
  }

  const pager = h("div", { class: "pager" });

  function show(id) {
    if (!ORDER.includes(id)) id = ORDER[0];
    document.querySelectorAll("[data-section]").forEach((s) => (s.hidden = s.dataset.section !== id));
    toc.querySelectorAll("a[data-target]").forEach((a) => a.classList.toggle("active", a.dataset.target === id));
    const idx = ORDER.indexOf(id);
    pager.replaceChildren(
      idx > 0 ? h("a", { class: "btn ghost", href: "#" + ORDER[idx - 1] }, "← ก่อนหน้า") : h("span"),
      idx < ORDER.length - 1 ? h("a", { class: "btn primary", href: "#" + ORDER[idx + 1] }, "ถัดไป →") : h("span")
    );
  }

  function init() {
    renderChapterNav(C.id);
    buildToc();
    content.append(buildLeanIntro());
    if (TUTORIAL) content.append(buildTutorial());
    SECTIONS.forEach((s, i) => content.append(buildSection(s, i)));
    content.append(buildQuiz(), pager);
    window.addEventListener("hashchange", () => { show(location.hash.slice(1)); window.scrollTo({ top: 0 }); });
    show(location.hash.slice(1));
  }

  // สำหรับตรวจสอบ/ส่งออกโค้ด (ใช้ใน console ได้)
  window.LEAN_EXPORT = { problemCode, solutionCode, leanUrl, all: () => [WARMUP, ...SECTIONS.flatMap((s) => [s.example, ...s.exercises])],
    tutorials: () => (TUTORIAL ? TUTORIAL.items : []), tutorialCode, leanFile };

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init);
  else init();
})();
