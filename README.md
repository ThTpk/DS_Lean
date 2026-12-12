# แบบฝึกหัด Discrete Structure

เว็บแบบฝึกหัดรายวิชา Discrete Structure แบ่งบทตามโครงสร้างรายวิชา (static site สำหรับ GitHub Pages)

**เว็บไซต์:** https://thtpk.github.io/DS_Lean/

## บทเรียน

| บท | หัวข้อ | สถานะ |
|---|---|---|
| 1 | Introduction | ✅ พร้อมใช้ (17 ข้อ + อุ่นเครื่อง + แบบทดสอบ 10 ข้อ) |
| 2 | Set, Relation, Function | ✅ พร้อมใช้ (21 ข้อ + อุ่นเครื่อง + แบบทดสอบ 10 ข้อ) |
| 3 | Proofs and Induction | ✅ พร้อมใช้ (21 ข้อ + แบบทดสอบ 8 ข้อ) |
| 4 | Number Theory | ✅ พร้อมใช้ (23 ข้อ + อุ่นเครื่อง + แบบทดสอบ 9 ข้อ) |
| 5 | Counting | ✅ พร้อมใช้ (19 ข้อ + อุ่นเครื่อง + แบบทดสอบ 10 ข้อ) |
| 6 | Probability | ✅ พร้อมใช้ (18 ข้อ + อุ่นเครื่อง + แบบทดสอบ 10 ข้อ) |
| 7 | Propositional Logic and Logic Inference | ✅ พร้อมใช้ (22 ข้อ + อุ่นเครื่อง + แบบทดสอบ 10 ข้อ) |
| 8 | Graph Theory | ✅ พร้อมใช้ (18 ข้อ + อุ่นเครื่อง + แบบทดสอบ 10 ข้อ) |

นอกจากนี้มีหน้า **📖 คู่มือการใช้ Lean** (`lean-guide.html`) ลิงก์จากหน้าแรกและเมนูด้านบนของทุกหน้า

### บทที่ 1 · Introduction (Lean 4)
- ปูพื้น Lean 4 สำหรับผู้เริ่มต้น: โครงสร้าง `theorem … := by`, คำสั่ง `rfl` / `norm_num` / `decide`
- ตัวเชื่อม ∧ ∨ → (`intro`, `constructor`, `left`/`right`, `obtain`, `rcases`) และตัวบ่งปริมาณ ∀ ∃ (`intro`, `use`, ตัวอย่างค้าน)
- Discrete vs Continuous: ไม่มีจำนวนนับระหว่าง 2 กับ 3, จำนวนจริงหนาแน่น, จำนวนจริงบวกไม่มีตัวน้อยที่สุด
- แบบทดสอบ **บทนำ**

### บทที่ 2 · Set, Relation, Function (Lean 4)
- Set: De Morgan, การแจกแจง, ผลต่างสมมาตร, เพาเวอร์เซต, $|A \cap B|$ จาก $|A \cup B|$ (`ext x` + `simp only` + `tauto`)
- Relation: reflexive / symmetric / transitive / antisymmetric (นิยามไว้ในบทเป็น `IsReflexive` ฯลฯ เพราะ Mathlib รุ่นล่าสุดเลิกใช้ชื่อเดิม), equivalence relation, ตัวอย่างค้าน
- Function: injective / surjective / bijective, การประกอบฟังก์ชัน, ฟังก์ชันผกผัน
- แบบทดสอบ **จำแนกความสัมพันธ์และฟังก์ชัน**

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

### บทที่ 4 · Number Theory (Lean 4)
- Divisibility, Prime & Factorization, Greatest Common Divisor, Modular Arithmetic
- หน้า **Lean สำหรับทฤษฎีจำนวน**: tactic ที่ใช้ในบทนี้ (`norm_num`, `decide`, `unfold Int.ModEq`, `calc`, `exact?` ฯลฯ) และแบบฝึกอุ่นเครื่อง
- แบบฝึกหัด 23 ข้อ: สมบัติการหารลงตัวทั้ง 6 ข้อจากสไลด์, แยกตัวประกอบ 91 / 11011, gcd ด้วยการแยกตัวประกอบและขั้นตอนวิธีของยุคลิด (เขียนแต่ละขั้นด้วย `calc`), สมบัติของการสมภาค (`a ≡ b [ZMOD n]`)
- แบบทดสอบ **คำนวณทฤษฎีจำนวน** (gcd, แยกตัวประกอบ, mod)

### บทที่ 5 · Counting (Lean 4)
- Rules of Sum / Product (PIN, รหัสผ่าน, |A × B|), Permutation / Combination (READER, ORANGE, กรรมการ, Pascal, ∑C(n,k) = 2ⁿ)
- Pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt` และแบบทั่วไป), Inclusion–Exclusion (พิสูจน์สูตรสามเซต, นับจำนวนเฉพาะสัมพัทธ์กับ 70)
- โจทย์คำนวณให้ Lean ยืนยันคำตอบด้วย `decide` / `norm_num` ส่วนการให้เหตุผลอยู่ใน “แนวคิดบนกระดาษ”
- แบบทดสอบ **โจทย์การนับ**

### บทที่ 6 · Probability (Lean 4)
- นิยาม `prob S A` = |A|/|S| (ผลลัพธ์มีโอกาสเท่ากัน) และ `condProb` ให้ไว้ในโค้ด พร้อมทฤษฎีบท `prob_eq` สำหรับแทนค่าจากการนับ
- ลูกเต๋า เหรียญ ไพ่โป๊กเกอร์ (four of a kind, one pair), กฎการบวกและกฎส่วนเติมเต็ม (พิสูจน์จริง), เหตุการณ์อิสระ
- ความน่าจะเป็นแบบมีเงื่อนไข (กาแฟ/ชา, ห้องว่าง, ลูก 3 คน), ความน่าจะเป็นรวม และกฎของเบย์ (พิสูจน์ + โรคหายาก, ช่องสัญญาณไบนารี)
- แบบทดสอบ **โจทย์ความน่าจะเป็น**

### บทที่ 7 · Propositional Logic and Logic Inference (Lean 4)
- Truth Tables: tautology / contradiction / contingent / inconsistent ด้วย `Bool` และ `decide`
- Rules of Replacement: DM, Trans, Impl, Exp, Dist, DN, Equiv พิสูจน์ด้วย `↔`
- Rules of Inference: MP, MT, DS, HS, CD, Abs และ Direct Deduction (Activity ในสไลด์)
- Indirect Deduction: conditional proof, indirect proof (`by_contra`), คดีขนแมว, ตัวอย่างฝนตก
- แบบทดสอบ **กฎการอนุมานและการจำแนกประพจน์**

> เฉลย Lean ทุกข้อตรวจแล้วบน Lean 4 Web (Latest Mathlib, Lean v4.37.0-rc2): ไม่มี error/warning และไม่ใช้ `sorry`
>
> ซ่อนปุ่มเฉลยได้โดยตั้ง `window.SHOW_LEAN_SOLUTIONS = false` ใน `assets/js/app.js` (มีผลทุกบท)
> (เฉลยยังอยู่ในซอร์สของหน้าเว็บ ถ้าไม่ต้องการให้นักศึกษาเข้าถึงเลยควรลบฟิลด์ `solution` ออก)

### บทที่ 8 · Graph Theory (Lean 4)
- ใช้ `SimpleGraph` ของ Mathlib พร้อมกราฟตัวอย่าง `P4` (เส้นทาง) และ `C4` (วัฏจักร)
- ศัพท์พื้นฐานและดีกรี, ทฤษฎีบทการจับมือ (หาจำนวนเส้นเชื่อม, ลำดับดีกรีที่เป็นไปไม่ได้, จำนวนจุดยอดดีกรีคี่เป็นคู่)
- กราฟบริบูรณ์ Kₙ (เส้นเชื่อม C(n,2), ดีกรี n − 1), แนวเดิน, ความเชื่อมโยง และการระบายสี (C₄ ได้ 2 สี, K₃ ไม่ได้)
- แบบทดสอบ **โจทย์ทฤษฎีกราฟ** (รวมเงื่อนไขออยเลอร์และต้นไม้)

## โครงสร้างไฟล์

```
index.html                หน้าแรก (การ์ดบทเรียน)
intro.html                บทที่ 1 Introduction          (<body data-chapter="intro">)
set.html                  บทที่ 2 Set, Relation, Function (<body data-chapter="set">)
proofs.html               บทที่ 3 Proofs and Induction  (<body data-chapter="proofs">)
number.html               บทที่ 4 Number Theory         (<body data-chapter="number">)
counting.html             บทที่ 5 Counting              (<body data-chapter="counting">)
probability.html          บทที่ 6 Probability           (<body data-chapter="probability">)
logic.html                บทที่ 7 Propositional Logic   (<body data-chapter="logic">)
graph.html                บทที่ 8 Graph Theory          (<body data-chapter="graph">)
lean-guide.html           คู่มือการใช้ Lean
assets/css/style.css
assets/js/course.js       โครงสร้างรายวิชา (แก้ status เป็น "ready" + href เมื่อเพิ่มบทใหม่)
assets/js/app.js          ฟังก์ชันร่วม: ความคืบหน้า, KaTeX, เมนู, ตั้งค่า LEAN_WEB / SHOW_LEAN_SOLUTIONS
assets/js/home.js         หน้าแรก
assets/js/intro-data.js   โจทย์ทั้งหมดของบทที่ 1
assets/js/set-data.js     โจทย์ทั้งหมดของบทที่ 2
assets/js/proofs-data.js  โจทย์ทั้งหมดของบทที่ 3 + นิยาม Lean
assets/js/counting-data.js โจทย์ทั้งหมดของบทที่ 5
assets/js/probability-data.js โจทย์ทั้งหมดของบทที่ 6
assets/js/logic-data.js   โจทย์ทั้งหมดของบทที่ 7
assets/js/graph-data.js   โจทย์ทั้งหมดของบทที่ 8
assets/js/number-data.js  โจทย์ทั้งหมดของบทที่ 4
assets/js/chapter.js      ตัวแสดงผลหน้าบท (ใช้ร่วมกันทุกบท อ่านข้อมูลจาก window.CHAPTER_DATA[data-chapter])
assets/js/tutorial-data.js  Tutorial “ฝึกใช้ Lean ทีละขั้น” ของทุกบท (ตารางตัวแปร/operation + ตัวอย่างพร้อมขั้นตอน)
assets/js/tutorial-goals.js สถานะ (goal) หลังแต่ละขั้นของ tutorial — สร้างจากผลรันจริงบน Lean 4 Web
assets/js/guide-data.js   เนื้อหาคู่มือการใช้ Lean (หัวข้อ + case study)
assets/js/guide-goals.js  สถานะ (goal) หลังแต่ละขั้นของ case study ในคู่มือ
assets/js/guide.js        ตัวแสดงผลหน้าคู่มือ
```

## การเพิ่มบทใหม่

1. คัดลอก `number.html` เป็นหน้าใหม่ แก้ `data-chapter`, ชื่อไฟล์ข้อมูล, title และ footer
2. สร้าง `assets/js/<บท>-data.js` ตามรูปแบบ `number-data.js` (ห่อด้วย `(function () { ... })()` แล้วลงทะเบียน `window.CHAPTER_DATA.<id> = {...}`) — id ของโจทย์ต้องไม่ซ้ำกับบทอื่น
3. เพิ่ม `<script>` ของไฟล์ข้อมูลใน `index.html` และแก้ `status: "ready"` + `href` ใน `course.js`

## Tutorial ฝึกใช้ Lean ทีละขั้น
ทุกบทมีหน้า **ฝึกใช้ Lean ทีละขั้น** (ต่อจาก “เริ่มต้นกับ Lean”) ประกอบด้วย
- ขั้นตอนการพิสูจน์ด้วย Lean 6 ขั้น (ใช้ได้กับทุกข้อ)
- ตารางตัวแปรและ operation ที่ใช้ในบทนั้น พร้อมวิธีพิมพ์สัญลักษณ์
- ตัวอย่าง 3 ข้อ แต่ละข้อมีโจทย์ → บทพิสูจน์บนกระดาษ → ตารางแปลงเป็น Lean ทีละบรรทัด (โค้ด / ทำอะไร / สถานะใน Infoview หลังบรรทัดนั้น) → โค้ดเต็มพร้อมปุ่มเปิดใน Lean 4 Web

เนื้อหาอยู่ใน `assets/js/tutorial-data.js` (คีย์ตาม id ของบท) ส่วนคอลัมน์สถานะอ่านจาก `assets/js/tutorial-goals.js`
ซึ่งได้จากการรันโค้ดแต่ละขั้นพร้อม `trace_state` บน Lean 4 Web — ถ้าแก้ขั้นตอนของตัวอย่าง ต้องสร้างไฟล์นี้ใหม่
(ถ้าไม่มีข้อมูลสถานะ หน้าเว็บจะแสดง “(ดูใน Infoview)” แทน)

## คู่มือการใช้ Lean
หน้า `lean-guide.html` มี 12 หัวข้อ: Lean คืออะไร · เริ่มใช้ Lean 4 Web (Infoview, พิมพ์สัญลักษณ์) · หน้าจอจำลองการทำโจทย์ทีละขั้น (คี่ × คี่ = คี่ พร้อมคอมเมนต์เทียบบทพิสูจน์บนกระดาษทุกบรรทัด) · โครงสร้างไฟล์และไวยากรณ์ ·
ชนิดข้อมูลและกับดัก (ℕ ลบ/หาร, coercion) · ตารางตรรกะ (พิสูจน์/ใช้ แต่ละตัวเชื่อม) · คลังคำสั่ง tactic · แม่แบบวิธีพิสูจน์ ·
Case study 6 ข้อ (แย้งสลับที่/ข้อขัดแย้ง, อุปนัย, เซต, ∃!, ตัวอย่างค้าน, แยกกรณี) พร้อมสถานะ Infoview ทุกขั้น ·
การตรวจงาน (`#print axioms`, เช็กลิสต์ผู้เรียน, ขั้นตอนผู้ตรวจ) · อ่าน error 9 แบบพร้อมข้อความจริงจาก Lean · อภิธานศัพท์

แก้เนื้อหาใน `assets/js/guide-data.js` — ถ้าแก้ขั้นตอนของ case study ต้องสร้าง `guide-goals.js` ใหม่ด้วยวิธีเดียวกับ tutorial

## การเพิ่มโจทย์

> **รูปแบบสมการต่อเนื่อง:** ในบทพิสูจน์บนกระดาษ ให้เขียนเครื่องหมาย = (หรือ <, ≤, ≡, ≈) บรรทัดละหนึ่งอัน ด้วย
> `$$\begin{aligned} ab &= (2k+1)(2l+1) \\ &= 4kl + 2k + 2l + 1 \\ &= 2(2kl + k + l) + 1 \end{aligned}$$`
> ไม่เขียน `$ab = … = … = …$` ต่อกันในบรรทัดเดียว

เพิ่ม object ใน `exercises` ของหมวดที่ต้องการในไฟล์ข้อมูลของบท (เช่น `assets/js/proofs-data.js`):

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
