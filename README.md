# แบบฝึกหัด Discrete Structure

เว็บแบบฝึกหัดรายวิชา Discrete Structure แบ่งบทตามโครงสร้างรายวิชา (static site สำหรับ GitHub Pages)

**เว็บไซต์:** https://thtpk.github.io/DS_Lean/

## บทเรียน

| บท | หัวข้อ | สถานะ |
|---|---|---|
| 1 | Introduction | กำลังพัฒนา |
| 2 | Set, Relation, Function | กำลังพัฒนา |
| 3 | Proofs and Induction | ✅ พร้อมใช้ (21 ข้อ + แบบทดสอบ 8 ข้อ) |
| 4 | Number Theory | กำลังพัฒนา |
| 5 | Counting | กำลังพัฒนา |
| 6 | Probability | กำลังพัฒนา |
| 7 | Propositional Logic and Logic Inference | กำลังพัฒนา |
| 8 | Graph Theory | กำลังพัฒนา |

### บทที่ 3 · Proofs and Induction (เขียนบทพิสูจน์ด้วย Lean 4)
- Direct Proof, Proof by Contrapositive, Proof by Contradiction, Proof by Cases and Examples, Proof by Induction
- หน้า **เริ่มต้นกับ Lean**: วิธีใช้ Lean 4 Web, การพิมพ์สัญลักษณ์, ตาราง tactic เทียบกับบทพิสูจน์บนกระดาษ และแบบฝึกอุ่นเครื่อง
- แต่ละวิธีมี: แนวคิด + รูปแบบตรรกะ, ตัวอย่างจากสไลด์ (บนกระดาษคู่กับโค้ด Lean)
- แบบฝึกหัด 21 ข้อ: โจทย์เป็น `theorem … := by sorry` ให้นักศึกษาแทน `sorry` ด้วยบทพิสูจน์
  - ปุ่ม **เปิดใน Lean 4 Web** เปิดโค้ดที่ https://live.lean-lang.org/ เพื่อให้ Lean ตรวจ
  - คำใบ้คณิตศาสตร์ / คำใบ้ Lean ทีละขั้น, แนวคิดบนกระดาษ, เฉลย Lean
  - ช่อง **ส่งคำตอบ**: วางโค้ดที่ผ่านแล้ว ระบบตรวจเบื้องต้นว่าไม่มี `sorry`/`admit`/`axiom` และบรรทัดโจทย์ไม่ถูกแก้ แล้วบันทึกความคืบหน้า
- แบบทดสอบ **เลือกวิธีพิสูจน์**
- ความคืบหน้าและโค้ดที่วางไว้บันทึกใน `localStorage` ของเบราว์เซอร์ผู้เรียน

> เฉลย Lean ทุกข้อตรวจแล้วบน Lean 4 Web (Latest Mathlib, Lean v4.37.0-rc2): ไม่มี error/warning และไม่ใช้ `sorry`
>
> ซ่อนปุ่มเฉลยได้โดยตั้ง `window.SHOW_LEAN_SOLUTIONS = false` ใน `assets/js/proofs-data.js`
> (เฉลยยังอยู่ในซอร์สของหน้าเว็บ ถ้าไม่ต้องการให้นักศึกษาเข้าถึงเลยควรลบฟิลด์ `solution` ออก)

## โครงสร้างไฟล์

```
index.html                หน้าแรก (การ์ดบทเรียน)
proofs.html               บทที่ 3 Proofs and Induction
assets/css/style.css
assets/js/course.js       โครงสร้างรายวิชา (แก้ status เป็น "ready" + href เมื่อเพิ่มบทใหม่)
assets/js/app.js          ฟังก์ชันร่วม: ความคืบหน้า, KaTeX, เมนู
assets/js/home.js         หน้าแรก
assets/js/proofs-data.js  โจทย์ทั้งหมดของบทที่ 3 + นิยาม Lean (แก้/เพิ่มโจทย์ที่ไฟล์นี้)
assets/js/proofs.js       ตัวแสดงผลแบบฝึกหัด
```

## การเพิ่มโจทย์

เพิ่ม object ใน `exercises` ของหมวดที่ต้องการใน `assets/js/proofs-data.js`:

```js
{
  id: "d5",                        // ไม่ซ้ำกัน
  source: "extra",                 // "slide" หรือ "extra"
  title: "ชื่อโจทย์",
  statement: R`โจทย์ ใช้ $LaTeX$ ได้`,
  prelude: ["parity"],             // นิยามที่ต้องใส่ก่อนโจทย์: "parity", "square" หรือ []
  lean: R`theorem my_thm (n : ℤ) (h : IsEven n) : IsEven (3 * n) := by
  sorry`,
  solution: R`  obtain ⟨k, hk⟩ := h
  exact ⟨3 * k, by rw [hk]; ring⟩`,   // แทนที่บรรทัด sorry
  paper: [R`แนวคิดบนกระดาษ`],
  hints: ["คำใบ้คณิตศาสตร์"],
  leanHints: ["คำใบ้ Lean"]
}
```

ควรตรวจเฉลยใหม่บน Lean 4 Web ทุกครั้ง และตั้งชื่อ theorem ไม่ให้ซ้ำกับ Mathlib

## ทดสอบบนเครื่อง

```
python -m http.server 8765
```
แล้วเปิด http://localhost:8765

## เผยแพร่ด้วย GitHub Pages

Settings → Pages → Build and deployment → Source: **Deploy from a branch** → Branch: `main` / `(root)` → Save
