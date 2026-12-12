// ตัวแสดงผลหน้า "คู่มือการใช้ Lean" — อ่านเนื้อหาจาก window.GUIDE (guide-data.js)
// และสถานะ Infoview ของ case study จาก window.GUIDE_GOALS (guide-goals.js)
(function () {
  const { renderMath, h, renderChapterNav } = window.DS;
  const G = window.GUIDE;
  const GOALS = window.GUIDE_GOALS || [];
  const content = document.getElementById("content");
  const toc = document.getElementById("toc");

  const indent = (code) => code.split("\n").map((l) => "  " + l).join("\n");
  const caseCode = (cs) => cs.header + "\n" + cs.steps.map((s) => indent(s.code)).join("\n");
  const caseFile = (cs) => "import Mathlib\n\n" + (cs.prelude ? cs.prelude + "\n\n" : "") + caseCode(cs) + "\n";
  const leanUrl = (code) => (window.LEAN_WEB || "https://live.lean-lang.org/") + "#code=" + encodeURIComponent(code);
  const codeBlock = (code) => h("pre", { class: "code" }, h("code", {}, code));

  function copyButton(getText) {
    const label = "คัดลอกโค้ด";
    const b = h("button", { type: "button", class: "btn ghost" }, label);
    b.addEventListener("click", async () => {
      try { await navigator.clipboard.writeText(getText()); b.textContent = "คัดลอกแล้ว ✓"; }
      catch { b.textContent = "คัดลอกไม่สำเร็จ"; }
      setTimeout(() => (b.textContent = label), 1500);
    });
    return b;
  }

  function buildCase(cs, i) {
    const g = GOALS[i] || [];
    const goal = (k) => g[k] || "(ดูใน Infoview)";
    const row = (num, codeText, explain, state) => h("tr", {},
      h("td", { class: "num" }, num),
      h("td", {}, h("code", {}, codeText)),
      h("td", { html: explain }),
      h("td", {}, h("pre", { class: "goal" + (state === "No goals" ? " done" : "") }, state))
    );
    const box = h("div", { class: "example tutorial" },
      h("div", { class: "box-label" }, "🔎 " + cs.title),
      h("p", { class: "muted small" }, "วิธีพิสูจน์: " + cs.method),
      h("p", { class: "statement", html: cs.statement }),
      h("div", { class: "col-label" }, "① คิดและวางแผนบนกระดาษ"),
      h("ol", { class: "steps" }, cs.think.map((t) => h("li", { html: t }))),
      cs.prelude ? h("details", { class: "prelude" }, h("summary", {}, "นิยามที่ใช้ (อยู่ด้านบนของไฟล์)"), codeBlock(cs.prelude)) : null,
      h("div", { class: "col-label" }, "② แปลงเป็น Lean ทีละขั้น (คอลัมน์ขวาคือสิ่งที่ Infoview แสดงหลังรันบรรทัดนั้น)"),
      h("div", { class: "table-wrap" },
        h("table", { class: "tactics steps-table" },
          h("thead", {}, h("tr", {}, h("th", {}, "#"), h("th", {}, "โค้ด"), h("th", {}, "ทำอะไร / เทียบกับกระดาษ"), h("th", {}, "สถานะหลังขั้นนี้"))),
          h("tbody", {}, [row("0", cs.header, cs.setup, goal(0)), ...cs.steps.map((s, k) => row(String(k + 1), s.code, s.explain, goal(k + 1)))])
        )
      ),
      h("div", { class: "col-label" }, "③ โค้ดเต็ม"),
      codeBlock(caseCode(cs)),
      h("div", { class: "actions" },
        h("a", { class: "btn ghost", target: "_blank", rel: "noopener", href: leanUrl(caseFile(cs)) }, "ลองรันใน Lean 4 Web ↗"),
        copyButton(() => caseFile(cs))
      )
    );
    return box;
  }


  // ───── หน้าจอจำลอง Lean 4 Web (กดถัดไป/ก่อนหน้าเพื่อดูทีละขั้น) ─────
  const escH = (t) => t.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  function highlight(line) {
    const i = line.indexOf("--");
    const codePart = i >= 0 ? line.slice(0, i) : line;
    const comment = i >= 0 ? line.slice(i) : "";
    let out = escH(codePart)
      .replace(/\b(import|def|theorem|by)\b/g, '<span class="kw">$1</span>')
      .replace(/\bsorry\b/g, '<span class="sr">sorry</span>')
      .replace(/(#print axioms)/g, '<span class="kw">$1</span>');
    return out + (comment ? `<span class="cm">${escH(comment)}</span>` : "");
  }

  function buildDemo(D) {
    let cur = 0;
    const stepLabel = h("span", { class: "demo-count" });
    const dots = h("div", { class: "demo-dots" }, D.frames.map((f, i) =>
      h("button", { type: "button", title: f.title, onclick: () => go(i) }, String(i + 1))));
    const explain = h("div", { class: "demo-explain" });
    const editor = h("div", { class: "demo-editor" });
    const info = h("div", { class: "demo-info" });
    const prev = h("button", { type: "button", class: "btn ghost", onclick: () => go(cur - 1) }, "◀ ก่อนหน้า");
    const next = h("button", { type: "button", class: "btn primary", onclick: () => go(cur + 1) }, "ถัดไป ▶");

    function go(i) {
      cur = Math.max(0, Math.min(D.frames.length - 1, i));
      const f = D.frames[cur];
      stepLabel.textContent = `ขั้นที่ ${cur + 1} / ${D.frames.length} · ${f.title}`;
      [...dots.children].forEach((b, k) => b.classList.toggle("on", k === cur));
      prev.disabled = cur === 0; next.disabled = cur === D.frames.length - 1;
      explain.className = "demo-explain" + (f.mistake ? " mistake" : f.goal === "No goals" ? " ok" : "");
      explain.innerHTML = `<p>${f.explain}</p><p class="look"><b>สังเกตหน้าจอ:</b> ${f.look}</p>`;
      editor.replaceChildren(...f.lines.map((ln, k) => {
        const n = k + 1;
        return h("div", { class: "ln" + (n === f.cursor ? " cursor" : "") + (f.marks[n] ? " mark-" + f.marks[n] : "") },
          h("span", { class: "no" }, String(n)), h("span", { class: "tx", html: highlight(ln) || " " }));
      }));
      const box = (head, body, cls) => h("div", { class: "iv-box " + (cls || "") }, h("div", { class: "iv-head" }, head), h("pre", {}, body));
      info.replaceChildren(...[
        f.goal ? box(`▼ MathlibDemo.lean:${f.cursor}:${f.lines[f.cursor - 1].split("--")[0].trimEnd().length}  (สถานะ ณ เคอร์เซอร์)`, f.goal, f.goal === "No goals" ? "done" : "") : null,
        h("div", { class: "iv-all" }, `▼ All Messages (${f.msgs.length})`),
        ...(f.msgs.length ? f.msgs.map((m) => box(`MathlibDemo.lean:${m.pos} · ${m.kind}`, m.text, m.kind)) : [h("p", { class: "muted small" }, "ไม่มีข้อความ — ไม่มี error และไม่มีคำเตือน")])
      ].filter(Boolean));
    }
    const root = h("div", { class: "demo", tabindex: "0" },
      h("div", { class: "demo-top" }, stepLabel, dots),
      explain,
      h("div", { class: "demo-screen" },
        h("div", { class: "demo-bar" }, h("span", { class: "dotc" }), h("span", { class: "dotc" }), h("span", { class: "dotc" }), h("span", { class: "url" }, "live.lean-lang.org — Latest Mathlib")),
        h("div", { class: "demo-panes" }, editor, info)),
      h("div", { class: "actions" }, prev, next)
    );
    root.addEventListener("keydown", (e) => {
      if (e.key === "ArrowRight") { go(cur + 1); e.preventDefault(); }
      if (e.key === "ArrowLeft") { go(cur - 1); e.preventDefault(); }
    });
    go(0);
    return root;
  }

  function buildSection(sec, i) {
    const el = h("section", { class: "method guide", id: sec.id, "data-section": sec.id },
      h("div", { class: "eyebrow" }, `หัวข้อ ${i + 1}`),
      h("h2", {}, sec.title, h("small", {}, sec.sub)),
      h("div", { class: "guide-body", html: sec.html }),
      sec.cases ? G.cases.map(buildCase) : null,
      sec.demo ? buildDemo(G.demo) : null
    );
    renderMath(el);
    return el;
  }

  const ORDER = G.sections.map((s) => s.id);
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
    renderChapterNav("guide");
    toc.append(
      h("div", { class: "toc-title" }, "คู่มือการใช้ Lean"),
      h("nav", { class: "toc-links" }, G.sections.map((s, i) =>
        h("a", { href: "#" + s.id, "data-target": s.id }, h("span", {}, `${i + 1}. ${s.title}`)))),
      h("p", { class: "muted small" }, "พร้อมแล้ว? ไปทำแบบฝึกหัดที่ ", h("a", { href: "intro.html" }, "บทที่ 1"))
    );
    G.sections.forEach((s, i) => content.append(buildSection(s, i)));
    content.append(pager);
    window.addEventListener("hashchange", () => { show(location.hash.slice(1)); window.scrollTo({ top: 0 }); });
    show(location.hash.slice(1));
  }

  // สำหรับตรวจสอบ case study บน Lean 4 Web (ใช้ใน console)
  window.GUIDE_EXPORT = { caseCode, caseFile };

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init);
  else init();
})();
