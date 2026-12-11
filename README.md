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

### บทที่ 3 · Proofs and Induction
- Direct Proof, Proof by Contrapositive, Proof by Contradiction, Proof by Cases and Examples, Proof by Induction
- แต่ละวิธีมี: แนวคิด + รูปแบบตรรกะ, โครงบทพิสูจน์, ตัวอย่างจากสไลด์ (แสดงทีละขั้น) และแบบฝึกหัด
- แบบฝึกหัดแบบ **เรียงบรรทัดบทพิสูจน์** (Parsons problem) ที่มีบรรทัดหลอก พร้อมคำอธิบายเมื่อเลือกผิด, คำใบ้ทีละขั้น, เฉลย
- ช่อง **เขียนบทพิสูจน์เอง** พร้อมเกณฑ์ตรวจ (บันทึกอัตโนมัติในเบราว์เซอร์)
- แบบทดสอบ **เลือกวิธีพิสูจน์** ที่เหมาะสม
- ความคืบหน้าบันทึกใน `localStorage` ของเบราว์เซอร์ผู้เรียน

## โครงสร้างไฟล์

```
index.html                หน้าแรก (การ์ดบทเรียน)
proofs.html               บทที่ 3 Proofs and Induction
assets/css/style.css
assets/js/course.js       โครงสร้างรายวิชา (แก้ status เป็น "ready" + href เมื่อเพิ่มบทใหม่)
assets/js/app.js          ฟังก์ชันร่วม: ความคืบหน้า, KaTeX, เมนู
assets/js/home.js         หน้าแรก
assets/js/proofs-data.js  โจทย์ทั้งหมดของบทที่ 3 (แก้/เพิ่มโจทย์ที่ไฟล์นี้)
assets/js/proofs.js       ตัวแสดงผลแบบฝึกหัด
```

## การเพิ่มโจทย์

เพิ่ม object ใน `exercises` ของหมวดที่ต้องการใน `assets/js/proofs-data.js`:

```js
{
  id: "d5",                       // ไม่ซ้ำกัน
  source: "extra",                // "slide" หรือ "extra"
  title: "ชื่อโจทย์",
  statement: R`โจทย์ ใช้ $LaTeX$ ได้`,
  lines: [R`บรรทัดที่ 1`, R`บรรทัดที่ 2`],   // บทพิสูจน์ที่ถูก เรียงตามลำดับ
  swap: [[1, 2]],                 // (ไม่บังคับ) บรรทัดที่สลับลำดับกันได้
  distractors: [{ text: R`บรรทัดหลอก`, why: "เหตุผลที่ผิด" }],
  hints: ["คำใบ้ 1", "คำใบ้ 2"],
  rubric: ["เกณฑ์ 1", "เกณฑ์ 2"]
}
```

## ทดสอบบนเครื่อง

```
python -m http.server 8765
```
แล้วเปิด http://localhost:8765

## เผยแพร่ด้วย GitHub Pages

Settings → Pages → Build and deployment → Source: **Deploy from a branch** → Branch: `main` / `(root)` → Save
