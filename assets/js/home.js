// หน้าแรก: การ์ดบทเรียนตามโครงสร้างรายวิชา
(function () {
  const { Progress, h, renderChapterNav } = window.DS;

  // จำนวนข้อของแต่ละบทที่มีแบบฝึกหัดแล้ว
  const exerciseIds = {};
  for (const [id, c] of Object.entries(window.CHAPTER_DATA || {})) {
    exerciseIds[id] = [...(c.warmup ? [c.warmup.id] : []), ...c.sections.flatMap((s) => s.exercises.map((e) => e.id))];
  }

  function init() {
    renderChapterNav(null);
    const grid = document.getElementById("chapters");
    for (const ch of window.COURSE) {
      const ready = ch.status === "ready";
      let status;
      if (ready) {
        const ids = exerciseIds[ch.id] || [];
        const done = Progress.count(ids);
        status = h("div", { class: "status" },
          h("span", { class: "badge ready" }, "พร้อมฝึก"), ` ${done} / ${ids.length} ข้อ`,
          h("div", { class: "bar" }, h("span", { style: `width:${ids.length ? (100 * done) / ids.length : 0}%` }))
        );
      } else {
        status = h("div", { class: "status" }, h("span", { class: "badge soon" }, "กำลังพัฒนา"));
      }
      grid.append(
        h(ready ? "a" : "div", { class: "card" + (ready ? "" : " soon"), href: ready ? ch.href : null },
          h("div", { class: "no" }, `บทที่ ${ch.no}`),
          h("h2", {}, ch.title),
          h("div", { class: "th" }, ch.th),
          h("ul", {}, ch.topics.map((t) => h("li", {}, t))),
          status
        )
      );
    }
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init);
  else init();
})();
