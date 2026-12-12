// ส่วนที่ใช้ร่วมกันทุกหน้า: การจัดเก็บความคืบหน้า, การแสดงสูตร, เมนู
// ข้อมูลแต่ละบทลงทะเบียนที่นี่ (ดู assets/js/*-data.js)
window.CHAPTER_DATA = window.CHAPTER_DATA || {};
// Lean 4 Web ที่ใช้ตรวจบทพิสูจน์
window.LEAN_WEB = "https://live.lean-lang.org/";
// แสดงปุ่ม "ดูเฉลย" หรือไม่ (ตั้งเป็น false ถ้าไม่ต้องการให้นักศึกษาเห็นเฉลย)
window.SHOW_LEAN_SOLUTIONS = true;

(function () {
  const KEY = "ds-progress-v1";

  const Progress = {
    all() {
      try { return JSON.parse(localStorage.getItem(KEY)) || {}; } catch { return {}; }
    },
    isDone(id) { return !!this.all()[id]; },
    set(id, done) {
      const p = this.all();
      if (done) p[id] = true; else delete p[id];
      localStorage.setItem(KEY, JSON.stringify(p));
      document.dispatchEvent(new CustomEvent("progress-change"));
    },
    count(ids) { const p = this.all(); return ids.filter((id) => p[id]).length; },
    // ล้างความคืบหน้าและโค้ดที่วางไว้ของข้อที่ระบุ (ไม่กระทบบทอื่น)
    reset(ids) {
      const p = this.all();
      for (const id of ids) { delete p[id]; localStorage.removeItem("ds-note-" + id); }
      localStorage.setItem(KEY, JSON.stringify(p));
      document.dispatchEvent(new CustomEvent("progress-change"));
    }
  };

  function renderMath(el) {
    if (typeof window.renderMathInElement !== "function") return;
    window.renderMathInElement(el, {
      delimiters: [
        { left: "$$", right: "$$", display: true },
        { left: "$", right: "$", display: false }
      ],
      throwOnError: false
    });
  }

  function h(tag, attrs, ...children) {
    const el = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs || {})) {
      if (k === "class") el.className = v;
      else if (k === "html") el.innerHTML = v;
      else if (k.startsWith("on")) el.addEventListener(k.slice(2), v);
      else if (v !== false && v != null) el.setAttribute(k, v === true ? "" : v);
    }
    for (const c of children.flat()) {
      if (c == null || c === false) continue;
      el.append(c.nodeType ? c : document.createTextNode(c));
    }
    return el;
  }

  function shuffle(arr) {
    const a = arr.slice();
    for (let i = a.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  }

  // แถบรายชื่อบทในหัวเว็บ
  function renderChapterNav(currentId) {
    const nav = document.getElementById("chapter-nav");
    if (!nav || !window.COURSE) return;
    nav.append(h("a", { class: "chip guide" + (currentId === "guide" ? " current" : ""), href: "lean-guide.html", title: "คู่มือการใช้ Lean" }, "📖 คู่มือ Lean"));
    for (const ch of window.COURSE) {
      const ready = ch.status === "ready";
      nav.append(
        h(ready ? "a" : "span", {
          class: "chip" + (ch.id === currentId ? " current" : "") + (ready ? "" : " disabled"),
          href: ready ? ch.href : null,
          title: ready ? ch.title : ch.title + " (กำลังพัฒนา)"
        }, `${ch.no}. ${ch.title}`)
      );
    }
  }

  window.DS = { Progress, renderMath, h, shuffle, renderChapterNav };
})();
