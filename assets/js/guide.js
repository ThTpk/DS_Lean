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

  function buildSection(sec, i) {
    const el = h("section", { class: "method guide", id: sec.id, "data-section": sec.id },
      h("div", { class: "eyebrow" }, `หัวข้อ ${i + 1}`),
      h("h2", {}, sec.title, h("small", {}, sec.sub)),
      h("div", { class: "guide-body", html: sec.html }),
      sec.cases ? G.cases.map(buildCase) : null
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
