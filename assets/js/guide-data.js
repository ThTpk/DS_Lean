// เนื้อหาหน้า "คู่มือการใช้ Lean" (lean-guide.html)
// sections: หัวข้อที่แสดงทีละหน้า (html) · cases: case study ที่มีตารางขั้นตอน (สถานะจาก guide-goals.js)
(function () {
  const R = String.raw;
  const esc = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  const code = (s) => `<pre class="code"><code>${esc(s)}</code></pre>`;
  const c = (s) => `<code>${esc(s)}</code>`;
  const table = (head, rows) =>
    `<div class="table-wrap"><table class="tactics"><thead><tr>${head.map((x) => `<th>${x}</th>`).join("")}</tr></thead><tbody>` +
    rows.map((r) => `<tr>${r.map((x) => `<td>${x}</td>`).join("")}</tr>`).join("") + `</tbody></table></div>`;
  const note = (s) => `<p class="warn">${s}</p>`;
  const tip = (s) => `<div class="tipbox">${s}</div>`;

  const PARITY = R`def IsEven (n : ℤ) : Prop := ∃ k, n = 2 * k
def IsOdd (n : ℤ) : Prop := ∃ k, n = 2 * k + 1

theorem even_or_odd (n : ℤ) : IsEven n ∨ IsOdd n := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

theorem not_even_iff_odd (n : ℤ) : ¬ IsEven n ↔ IsOdd n := by
  constructor
  · intro h
    rcases even_or_odd n with he | ho
    · exact absurd he h
    · exact ho
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    omega`;

  const sections = [
    // ─────────────────────────────────────────────
    {
      id: "what", title: "Lean คืออะไร", sub: "ผู้ช่วยพิสูจน์ที่ตรวจทุกขั้นของบทพิสูจน์",
      html: `
<p><b>Lean 4</b> เป็นทั้งภาษาโปรแกรมและ <b>ผู้ช่วยพิสูจน์ (proof assistant)</b> เราเขียนข้อความทางคณิตศาสตร์ (ทฤษฎีบท) และบทพิสูจน์ในรูปแบบที่คอมพิวเตอร์อ่านได้ แล้ว Lean จะตรวจว่าทุกขั้นถูกต้องตามกฎของตรรกศาสตร์ ถ้ามีขั้นใดผิดหรือขาดไป Lean จะไม่ยอมรับ</p>
<p><b>Mathlib</b> คือคลังคณิตศาสตร์ของ Lean ที่มีนิยามและทฤษฎีบทหลายแสนข้อ เช่น จำนวนเฉพาะ ห.ร.ม. เซต กราฟ — ทุกไฟล์ในเว็บนี้ขึ้นต้นด้วย ${c("import Mathlib")} เพื่อใช้คลังนี้</p>
<h3>บทพิสูจน์บนกระดาษ กับ บทพิสูจน์ใน Lean</h3>
${table(["", "บนกระดาษ", "ใน Lean"], [
  ["ผู้ตรวจ", "ผู้สอน / ผู้อ่าน", "โปรแกรม Lean (ตรวจทุกขั้นโดยอัตโนมัติ)"],
  ["ขั้นที่ “เห็นได้ชัด”", "ข้ามได้", "ต้องมีคำสั่งรองรับ แต่คำสั่งอัตโนมัติ เช่น <code>ring</code> <code>omega</code> <code>linarith</code> ช่วยปิดขั้นง่าย ๆ ได้"],
  ["ความผิดพลาด", "อาจหลุดรอดไปได้", "ไม่ผ่านการตรวจ — มี error บอกตำแหน่ง"],
  ["ผลตอบรับ", "รอผู้ตรวจ", "ทันที: แผง Infoview แสดงสิ่งที่ยังต้องพิสูจน์หลังทุกบรรทัด"]
])}
<h3>Lean ทำงานอย่างไร (ภาพรวม)</h3>
<ol class="howto">
  <li>เราเขียน ${c("theorem ชื่อ : ข้อความ := by …")} — ข้อความหลัง <code>:</code> คือ <b>เป้าหมาย (goal)</b></li>
  <li>หลัง <code>by</code> เราเขียน <b>tactic</b> ทีละบรรทัด แต่ละคำสั่งเปลี่ยนเป้าหมายให้ง่ายขึ้น หรือแตกเป็นเป้าหมายย่อย</li>
  <li>เมื่อไม่มีเป้าหมายเหลือ (<b>No goals</b>) บทพิสูจน์เสร็จสมบูรณ์</li>
  <li>เบื้องหลัง Lean แปลง tactic ทั้งหมดเป็น <b>proof term</b> แล้วให้ <b>kernel</b> (ส่วนตรวจขนาดเล็กที่เชื่อถือได้) ตรวจซ้ำอีกชั้น</li>
</ol>
${tip("<b>สิ่งสำคัญที่สุด:</b> Lean ไม่ได้คิดบทพิสูจน์แทนเรา (ยกเว้นขั้นคำนวณง่าย ๆ) — เราต้องรู้ว่าจะพิสูจน์อย่างไรก่อน แล้วใช้ Lean ตรวจว่าความคิดนั้นถูกทุกขั้น จึงควร <b>เขียนบนกระดาษก่อนเสมอ</b>")}
<h3>ทำไมใช้ Lean ในรายวิชานี้</h3>
<ul>
  <li>ได้ผลตอบรับทันทีว่าบทพิสูจน์ถูกหรือไม่ ไม่ต้องรอตรวจ</li>
  <li>บังคับให้เห็นโครงสร้างของบทพิสูจน์ชัดเจน: สมมติอะไร ต้องแสดงอะไร ใช้กฎใด</li>
  <li>ฝึกความละเอียด — ขั้นที่มักข้ามบนกระดาษ (เช่น กรณีขอบ, ตัวหารเป็นศูนย์) Lean จะถามเสมอ</li>
</ul>`
    },

    // ─────────────────────────────────────────────
    {
      id: "start", title: "เริ่มใช้งาน Lean 4 Web", sub: "หน้าจอ แผง Infoview และการพิมพ์สัญลักษณ์",
      html: `
<p>ไม่ต้องติดตั้งโปรแกรม — เปิด <a href="https://live.lean-lang.org/" target="_blank" rel="noopener">live.lean-lang.org</a> ได้เลย (ครั้งแรกต้องรอโหลด Mathlib สักครู่ มุมขวาบนเลือกเวอร์ชัน <i>Latest Mathlib</i>)</p>
<h3>หน้าจอแบ่งเป็นสองฝั่ง</h3>
${table(["ฝั่ง", "คืออะไร", "ใช้อย่างไร"], [
  ["ซ้าย: Editor", "ที่เขียนโค้ด", "พิมพ์ได้เลย Lean ตรวจทันทีที่พิมพ์ — <b>เส้นใต้สีแดง</b> = error, <b>สีเหลือง/ฟ้า</b> = คำเตือน/ข้อมูล"],
  ["ขวา: Infoview", "แสดงสถานะของบทพิสูจน์ ณ ตำแหน่งเคอร์เซอร์", "คลิกท้ายบรรทัดใดก็ได้ จะเห็นเป้าหมายหลังบรรทัดนั้น"],
  ["Infoview → All Messages", "รวม error / warning ทั้งไฟล์", "ใช้ตรวจครั้งสุดท้ายว่าไม่มีอะไรค้าง"]
])}
<h3>อ่าน Infoview</h3>
${code(`case h
a b k : ℤ
hk : a = 2 * k
l : ℤ
hl : b = 2 * l
⊢ a + b = 2 * (k + l)`)}
<ul>
  <li><b>บรรทัดเหนือ ⊢</b> คือสิ่งที่มีให้ใช้ (context): ตัวแปร (${c("a b k : ℤ")}) และสมมติฐาน (${c("hk : a = 2 * k")}) — อ่านว่า “hk เป็นหลักฐานของ a = 2k”</li>
  <li><b>บรรทัดที่ขึ้นต้นด้วย ⊢</b> คือ <b>เป้าหมาย</b> — สิ่งที่ยังต้องพิสูจน์</li>
  <li><b>case h</b> คือชื่อเป้าหมาย (มีเมื่อเป้าหมายแตกเป็นหลายข้อ เช่น <code>case left</code>, <code>case right</code>, <code>case zero</code>, <code>case succ</code>)</li>
  <li>ถ้ามีหลายเป้าหมาย Infoview แสดงทุกข้อ — คำสั่งถัดไปทำงานกับ <b>ข้อแรก</b> เท่านั้น</li>
  <li>ชื่อที่มี <b>✝</b> เช่น ${c("n✝")} คือชื่อที่เข้าถึงไม่ได้ (Lean ตั้งให้) — ตั้งชื่อใหม่ด้วย ${c("rename_i")} หรือ ${c("intro")} / ${c("with")}</li>
  <li><b>No goals</b> = พิสูจน์เสร็จแล้ว</li>
</ul>
<h3>พิมพ์สัญลักษณ์</h3>
<p>พิมพ์ <code>\\</code> ตามด้วยชื่อ แล้วกด <kbd>Space</kbd> หรือ <kbd>Tab</kbd> — วางเมาส์บนสัญลักษณ์ใน editor เพื่อดูวิธีพิมพ์</p>
${table(["พิมพ์", "ได้", "ความหมาย", "พิมพ์", "ได้", "ความหมาย"], [
  ["<code>\\and</code>", "∧", "และ", "<code>\\N</code>", "ℕ", "จำนวนนับ"],
  ["<code>\\or</code>", "∨", "หรือ", "<code>\\Z</code>", "ℤ", "จำนวนเต็ม"],
  ["<code>\\neg</code>", "¬", "นิเสธ", "<code>\\Q</code>", "ℚ", "จำนวนตรรกยะ"],
  ["<code>\\to</code>", "→", "ถ้า…แล้ว / ฟังก์ชัน", "<code>\\R</code>", "ℝ", "จำนวนจริง"],
  ["<code>\\iff</code>", "↔", "ก็ต่อเมื่อ", "<code>\\in</code>", "∈", "เป็นสมาชิก"],
  ["<code>\\all</code>", "∀", "สำหรับทุก", "<code>\\notin</code>", "∉", "ไม่เป็นสมาชิก"],
  ["<code>\\ex</code>", "∃", "มีอย่างน้อยหนึ่ง", "<code>\\sub</code>", "⊆", "สับเซต"],
  ["<code>\\ne</code>", "≠", "ไม่เท่ากับ", "<code>\\cap</code> <code>\\cup</code>", "∩ ∪", "อินเตอร์เซกชัน ยูเนียน"],
  ["<code>\\le</code> <code>\\ge</code>", "≤ ≥", "อสมการ", "<code>\\^c</code>", "ᶜ", "ส่วนเติมเต็ม"],
  ["<code>\\mid</code>", "∣", "หารลงตัว", "<code>\\x</code>", "×", "ผลคูณคาร์ทีเซียน"],
  ["<code>\\equiv</code>", "≡", "สมภาค", "<code>\\sum</code>", "∑", "ผลบวก"],
  ["<code>\\<</code> <code>\\></code>", "⟨ ⟩", "วงเล็บประกอบ", "<code>\\.</code>", "·", "เริ่มเป้าหมายย่อย"],
  ["<code>\\l</code>", "←", "rw ย้อนทิศ", "<code>\\|-</code>", "⊢", "เป้าหมาย"]
])}
${note("ระวัง: <code>∣</code> (หารลงตัว, <code>\\mid</code>) ไม่ใช่ <code>|</code> บนแป้นพิมพ์ และ <code>·</code> (<code>\\.</code>) ไม่ใช่จุด <code>.</code>")}
<h3>ลำดับการทำงานกับเว็บนี้</h3>
<ol class="howto">
  <li>ในหน้าโจทย์ กด <b>เปิดใน Lean 4 Web</b> — โค้ดโจทย์ (มี <code>sorry</code>) จะเปิดในแท็บใหม่</li>
  <li>ลบ <code>sorry</code> แล้วเขียนบทพิสูจน์ทีละบรรทัด ดู Infoview ทุกครั้ง</li>
  <li>เมื่อขึ้น No goals และไม่มีเส้นแดง ให้เลือกโค้ดทั้งหมด (<kbd>Ctrl</kbd>+<kbd>A</kbd>) คัดลอก แล้ววางในช่อง <b>ส่งคำตอบ</b> ของเว็บนี้</li>
</ol>`
    },

    // ─────────────────────────────────────────────
    {
      id: "demo", title: "ตัวอย่างการทำโจทย์ทีละขั้น (จำลองหน้าจอ)", sub: "พิสูจน์ว่า คี่ × คี่ = คี่ ตั้งแต่เปิดโจทย์จนส่งงาน",
      html: `
<p>หน้าจอด้านล่างจำลอง Lean 4 Web ขณะทำโจทย์หนึ่งข้อ — ฝั่งซ้ายคือโค้ด (คอมเมนต์สีเทาท้ายบรรทัดบอกว่าบรรทัดนั้นตรงกับประโยคใดในบทพิสูจน์บนกระดาษ) ฝั่งขวาคือ Infoview <b>ทุกข้อความที่เห็นได้จากการรันจริง</b>
กด <b>ถัดไป ▶</b> (หรือปุ่มลูกศร ← → บนแป้นพิมพ์) เพื่อดูว่าหลังพิมพ์แต่ละบรรทัด Lean แสดงอะไร และควรอ่านอะไรจากหน้าจอ</p>
<div class="statement"><b>โจทย์:</b> ให้ $a, b \\in \\mathbb{Z}$ ถ้า $a$ และ $b$ เป็นจำนวนคี่ แล้ว $ab$ เป็นจำนวนคี่<br>
<b>บนกระดาษ:</b> ให้ $a = 2k + 1$, $b = 2l + 1$ จะได้$$\\begin{aligned}ab &= (2k + 1)(2l + 1) \\\\ &= 4kl + 2k + 2l + 1 \\\\ &= 2(2kl + k + l) + 1\\end{aligned}$$ ซึ่งเป็นจำนวนคี่ ∎</div>`,
      demo: true
    },

    // ─────────────────────────────────────────────
    {
      id: "syntax", title: "โครงสร้างไฟล์และไวยากรณ์", sub: "import, def, theorem, by, การเยื้อง และคอมเมนต์",
      html: `
${code(`import Mathlib                       -- 1. ใช้คลัง Mathlib (บรรทัดแรกเสมอ)

/-- n เป็นจำนวนคู่ -/                  -- 2. คอมเมนต์อธิบาย (doc comment)
def IsEven (n : ℤ) : Prop := ∃ k, n = 2 * k   -- 3. นิยาม

theorem even_add (a b : ℤ) (ha : IsEven a) (hb : IsEven b) :   -- 4. ทฤษฎีบท
    IsEven (a + b) := by
  obtain ⟨k, hk⟩ := ha               -- 5. บทพิสูจน์: tactic บรรทัดละคำสั่ง
  obtain ⟨l, hl⟩ := hb
  exact ⟨k + l, by rw [hk, hl]; ring⟩`)}
<h3>ส่วนประกอบของทฤษฎีบท</h3>
${table(["ส่วน", "ตัวอย่าง", "ความหมาย"], [
  ["คำสั่ง", c("theorem") + " / " + c("lemma") + " / " + c("example"), "<code>example</code> ไม่ต้องตั้งชื่อ ใช้ลองเล่น"],
  ["ชื่อ", c("even_add"), "ใช้อ้างถึงภายหลัง ห้ามซ้ำกับชื่อที่มีอยู่"],
  ["ตัวแปร", c("(a b : ℤ)"), "ประกาศตัวแปรและชนิด ใช้ได้ทั่วทั้งบทพิสูจน์"],
  ["สมมติฐาน", c("(ha : IsEven a)"), "สิ่งที่โจทย์ให้มา ชื่อ <code>ha</code> คือหลักฐาน"],
  ["เป้าหมาย", c(": IsEven (a + b)"), "ข้อความหลัง <code>:</code> ตัวสุดท้าย"],
  ["บทพิสูจน์", c(":= by …"), "<code>by</code> เริ่มโหมด tactic"]
])}
<h3>วงเล็บของตัวแปร</h3>
${table(["รูป", "ความหมาย", "ตัวอย่าง"], [
  [c("(x : ℝ)"), "ตัวแปรปกติ (explicit) ต้องระบุเมื่อเรียกใช้", c("my_thm 3")],
  [c("{α : Type*}"), "ตัวแปรที่ Lean เดาให้เอง (implicit)", "ชนิดของสมาชิกเซต"],
  [c("[Fintype V]"), "instance: ข้อกำหนดของชนิด (มีจำนวนจำกัด, เทียบค่าได้)", c("[DecidableEq V]")]
])}
<h3>การเยื้องและเป้าหมายย่อย</h3>
<ul>
  <li>ทุกบรรทัดของบทพิสูจน์เยื้องเท่ากัน (ปกติ 2 ช่อง) — Lean ใช้การเยื้องแบ่งบล็อก</li>
  <li>เมื่อมีหลายเป้าหมาย ใช้ ${c("·")} นำหน้าเพื่อทำเป้าหมายแรกให้เสร็จ บรรทัดต่อเนื่องของเป้าหมายนั้นเยื้องเพิ่มอีก 2 ช่อง</li>
  <li>${c("t1; t2")} ทำต่อกันในบรรทัดเดียว · ${c("t1 <;> t2")} ทำ t2 กับ<b>ทุก</b>เป้าหมายที่ t1 สร้าง</li>
  <li>${c("by tac")} ซ้อนในนิพจน์ได้ เช่น ${c("have h : 0 < 2 := by norm_num")}</li>
</ul>
${code(`theorem ex (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp        -- เป้าหมายแรก (p)
  · exact hq        -- เป้าหมายที่สอง (q)`)}
<h3>คอมเมนต์และคำสั่งตรวจสอบ</h3>
${table(["เขียน", "ผล"], [
  [c("-- ข้อความ"), "คอมเมนต์ถึงท้ายบรรทัด (Lean ไม่อ่าน)"],
  [c("/- ข้อความ -/"), "คอมเมนต์หลายบรรทัด"],
  [c("#check Nat.Prime"), "ดูชนิด/ข้อความของชื่อ → <code>Nat.Prime (p : ℕ) : Prop</code>"],
  [c("#check @dvd_trans"), "ดูทฤษฎีบทพร้อมสมมติฐานทั้งหมด → <code>a ∣ b → b ∣ c → a ∣ c</code>"],
  [c("#eval (7 : ℕ) / 2"), "คำนวณค่า → <code>3</code>"],
  [c("#print axioms ชื่อ"), "ตรวจว่าบทพิสูจน์ใช้ <code>sorry</code> หรือไม่ (ดูหัวข้อการตรวจงาน)"]
])}
<h3>ฟังก์ชันและการเรียกใช้</h3>
<ul>
  <li>เรียกฟังก์ชันโดยเว้นวรรค ไม่ต้องใส่วงเล็บ: ${c("f x")}, ${c("Nat.gcd 84 36")}, ${c("h hp")}</li>
  <li>ฟังก์ชันไม่ตั้งชื่อ: ${c("fun x => 2 * x + 1")}</li>
  <li>เรียกแบบจุด: ${c("A.card")} = ${c("Finset.card A")}, ${c("h.symm")}, ${c("h.1")} (ส่วนแรกของ ∧)</li>
  <li>ทฤษฎีบทก็เป็นฟังก์ชัน: ${c("dvd_trans h1 h2")} รับหลักฐานสองตัวแล้วให้หลักฐานใหม่</li>
</ul>`
    },

    // ─────────────────────────────────────────────
    {
      id: "types", title: "ชนิดข้อมูลและตัวแปร", sub: "ℕ ℤ ℚ ℝ, Prop, เซต, ฟังก์ชัน และกับดักที่พบบ่อย",
      html: `
<p>ทุกสิ่งใน Lean มี <b>ชนิด (type)</b> เขียนว่า ${c("x : T")} อ่านว่า “x มีชนิด T” ชนิดของจำนวนมีผลกับความหมายของการคำนวณ</p>
${table(["ชนิด", "คือ", "พิมพ์", "ข้อสังเกต"], [
  [c("ℕ"), "จำนวนนับ 0, 1, 2, …", "<code>\\N</code>", "<b>ลบไม่ติดลบ</b>: <code>3 - 5 = 0</code> · <b>หารปัดลง</b>: <code>7 / 2 = 3</code>"],
  [c("ℤ"), "จำนวนเต็ม", "<code>\\Z</code>", "หารปัดลง, <code>%</code> ได้เศษไม่ติดลบ: <code>-7 % 3 = 2</code>"],
  [c("ℚ"), "จำนวนตรรกยะ", "<code>\\Q</code>", "หารปกติ <code>(7 : ℚ) / 2 = 7/2</code> — ใช้ในบทความน่าจะเป็น"],
  [c("ℝ"), "จำนวนจริง", "<code>\\R</code>", "หารปกติ แต่ <code>decide</code> / <code>rfl</code> ใช้ไม่ได้ ใช้ <code>norm_num</code> แทน"],
  [c("Prop"), "ประพจน์ (ข้อความที่จริง/เท็จ)", "", "<code>p : Prop</code> คือข้อความ, <code>hp : p</code> คือหลักฐานว่าจริง"],
  [c("Bool"), "ค่าความจริง true / false", "", "ใช้แทนหัว/ก้อย, สองสี"],
  [c("Set α"), "เซต (อาจอนันต์) ของสมาชิกชนิด α", "", "พิสูจน์ด้วยตรรกะของสมาชิก (<code>ext</code>, <code>intro</code>)"],
  [c("Finset α"), "เซตจำกัด", "", "นับได้: <code>.card</code> · <code>decide</code> ตรวจได้"],
  [c("Fin n"), "{0, 1, …, n − 1}", "", "ใช้เป็นเซตจำกัดขนาด n"],
  [c("α → β"), "ฟังก์ชันจาก α ไป β", "<code>\\to</code>", "<code>f : ℝ → ℝ</code>"],
  [c("α × β"), "คู่อันดับ", "<code>\\x</code>", "<code>d.1</code>, <code>d.2</code> คือสมาชิกตัวแรก/ตัวที่สอง"]
])}
<h3>ยืนยันผลด้วย #eval</h3>
${code(`#eval (7 : ℕ) / 2      -- 3
#eval (3 : ℕ) - 5      -- 0
#eval (-7 : ℤ) % 3     -- 2
#eval (7 : ℚ) / 2      -- 7/2`)}
<h3>การระบุชนิดและการแปลงชนิด (coercion)</h3>
<ul>
  <li>ตัวเลขเฉย ๆ เช่น ${c("2")} Lean เดาชนิดจากบริบท ถ้าไม่มีบริบทจะเป็น ℕ — ระบุเองด้วย ${c("(2 : ℝ)")}</li>
  <li>เมื่อใช้ค่า ℕ ในที่ที่ต้องการ ℚ หรือ ℝ Lean ใส่ลูกศร ${c("↑")} ให้อัตโนมัติ เช่น ${c("↑18 / ↑36")} หมายถึงแปลง 18 ∈ ℕ เป็น ℚ</li>
  <li>ย้ายสมการจาก ℕ ไป ℚ/ℝ ด้วย ${c("exact_mod_cast h")} หรือ ${c("push_cast")}</li>
</ul>
${note("กับดักที่พบบ่อย: <code>n - 5 + 5 = n</code> <b>เป็นเท็จใน ℕ</b> เมื่อ n &lt; 5 (เพราะ 3 − 5 = 0) และ <code>2 / 4 = 1 / 2</code> ใน ℕ คือ <code>0 = 0</code> — ถ้าโจทย์เกี่ยวกับการลบหรือหาร ให้ตรวจชนิดก่อน")}
<h3>ตัวแปร สมมติฐาน และ “หลักฐาน”</h3>
<p>ใน Lean ข้อความ (Prop) ก็เป็นชนิด และบทพิสูจน์คือ <b>ค่า</b> ของชนิดนั้น:</p>
${table(["เขียน", "อ่านว่า"], [
  [c("n : ℕ"), "n เป็นจำนวนนับ"],
  [c("h : n > 2"), "h เป็นหลักฐานว่า n > 2"],
  [c("h : p → q"), "h เปลี่ยนหลักฐานของ p เป็นหลักฐานของ q — จึงเขียน <code>h hp : q</code> ได้"],
  [c("h : ∀ x, P x"), "h ให้หลักฐาน P x สำหรับ x ใดก็ได้ — <code>h 3 : P 3</code>"],
  [c("h : ∃ x, P x"), "h บรรจุพยาน x และหลักฐาน P x — ดึงออกด้วย <code>obtain ⟨x, hx⟩ := h</code>"]
])}`
    },

    // ─────────────────────────────────────────────
    {
      id: "logic", title: "ตรรกะ: พิสูจน์และใช้ตัวเชื่อม", sub: "ตารางหลัก — เจอสัญลักษณ์นี้ในเป้าหมาย / สมมติฐาน ทำอย่างไร",
      html: `
<p>หัวใจของการเขียนบทพิสูจน์ใน Lean คือ <b>ดูสัญลักษณ์ตัวนอกสุด</b> ของเป้าหมายหรือสมมติฐาน แล้วเลือกคำสั่งตามตารางนี้</p>
${table(["สัญลักษณ์", "ความหมาย", "อยู่ในเป้าหมาย (ต้องพิสูจน์)", "อยู่ในสมมติฐาน h (นำมาใช้)"], [
  [c("p → q"), "ถ้า p แล้ว q", c("intro hp") + " สมมติ p แล้วพิสูจน์ q", c("h hp") + " ได้ q (Modus Ponens) · " + c("apply h") + " เปลี่ยนเป้าหมาย q เป็น p"],
  [c("p ∧ q"), "และ", c("constructor") + " แยกสองเป้าหมาย · " + c("exact ⟨hp, hq⟩"), c("obtain ⟨hp, hq⟩ := h") + " · หรือ " + c("h.1") + ", " + c("h.2")],
  [c("p ∨ q"), "หรือ", c("left") + " หรือ " + c("right") + " เลือกข้างที่จะพิสูจน์", c("rcases h with hp | hq") + " แยกสองกรณี"],
  [c("¬ p"), "ไม่ (= p → False)", c("intro hp") + " แล้วหาข้อขัดแย้ง (เป้าหมาย False)", c("h hp") + " ได้ False · " + c("absurd hp h")],
  [c("p ↔ q"), "ก็ต่อเมื่อ", c("constructor") + " ได้ (→) และ (←)", c("h.mp") + " : p → q, " + c("h.mpr") + " : q → p · " + c("rw [h]")],
  [c("∀ x, P x"), "สำหรับทุก x", c("intro x") + " ให้ x ใด ๆ", c("h a") + " ได้ P a · " + c("specialize h a")],
  [c("∃ x, P x"), "มี x", c("use a") + " เสนอพยาน a แล้วพิสูจน์ P a", c("obtain ⟨x, hx⟩ := h")],
  [c("∃! x, P x"), "มี x เพียงตัวเดียว", c("use a") + " แล้ว " + c("constructor") + ": P a และ ∀ y, P y → y = a", c("obtain ⟨x, hx, huniq⟩ := h")],
  [c("a = b"), "เท่ากัน", c("rfl") + ", " + c("ring") + ", " + c("norm_num") + ", " + c("omega") + ", " + c("linarith"), c("rw [h]") + " แทน a ด้วย b · " + c("rw [← h]") + " แทน b ด้วย a"],
  [c("a ≠ b"), "ไม่เท่ากัน (= a = b → False)", c("intro h") + " แล้วหาข้อขัดแย้ง · " + c("norm_num") + ", " + c("omega"), c("h rfl") + " เมื่อรู้ a = b"],
  [c("False"), "ข้อขัดแย้ง", "ต้องใช้สมมติฐานที่ขัดกัน: " + c("exact h hp") + ", " + c("omega") + ", " + c("linarith") + ", " + c("contradiction"), c("exact absurd …") + " / " + c("contradiction") + " ปิดเป้าหมายใดก็ได้"],
  [c("True"), "จริงเสมอ", c("trivial"), "ไม่มีประโยชน์"]
])}
${tip("<b>จำง่าย:</b> เป้าหมาย = สร้าง (intro, constructor, left/right, use) · สมมติฐาน = แยก (obtain, rcases) หรือนำไปใช้ (h x, h hp, rw [h])")}
<h3>รูปแบบ term ที่ใช้บ่อย</h3>
${table(["เขียน", "สร้างหลักฐานของ"], [
  [c("⟨hp, hq⟩"), "p ∧ q (หรือ ∃ x, P x เมื่อเขียน ⟨a, ha⟩)"],
  [c("Or.inl hp") + " / " + c("Or.inr hq"), "p ∨ q"],
  [c("fun hp => …"), "p → q (หรือ ¬p เมื่อผลเป็น False)"],
  [c("⟨fun hp => …, fun hq => …⟩"), "p ↔ q"],
  [c("h.symm"), "b = a จาก h : a = b (หรือ G.Adj b a จาก G.Adj a b)"],
  [c("h1.trans h2"), "ต่อสองขั้น: a = c จาก a = b และ b = c"],
  [c("absurd hp hnp"), "อะไรก็ได้ จาก p และ ¬p"]
])}`
    },

    // ─────────────────────────────────────────────
    {
      id: "tactics", title: "คลังคำสั่ง (Tactic) โดยละเอียด", sub: "จัดกลุ่มตามหน้าที่ พร้อมตัวอย่างและข้อควรระวัง",
      html: `
<h3>1. จัดโครงสร้างบทพิสูจน์</h3>
${table(["คำสั่ง", "ทำอะไร", "ตัวอย่าง", "เทียบกระดาษ"], [
  [c("intro x hx"), "ถอด ∀ / → / ¬ ออกจากเป้าหมาย ตั้งชื่อตัวแปร/สมมติฐาน", c("intro n hn"), "“ให้ n … และสมมติ …”"],
  [c("exact e"), "ปิดเป้าหมายด้วยหลักฐาน e ที่ตรงพอดี", c("exact h1 hp"), "“ดังนั้น …”"],
  [c("apply h"), "ใช้ h : p → q กับเป้าหมาย q เหลือเป้าหมาย p", c("apply Nat.le_of_lt"), "“เพียงพอที่จะแสดงว่า …”"],
  [c("constructor"), "แยกเป้าหมาย ∧ / ↔ / ∃! เป็นหลายข้อ", c("constructor"), "“จะแสดงทั้งสองส่วน”"],
  [c("left") + " / " + c("right"), "เลือกข้างของ ∨", c("right"), "“แสดงข้างขวาก็พอ”"],
  [c("use a"), "เสนอพยานสำหรับ ∃ (แล้วลองปิดเป้าหมายง่าย ๆ ให้)", c("use 2 * k + 1"), "“เลือก …”"],
  [c("obtain ⟨x, hx⟩ := h"), "แยก ∃ / ∧ ในสมมติฐาน (ซ้อนได้)", c("obtain ⟨⟨a, ha⟩, hb⟩ := h"), "“จาก h ได้ …”"],
  [c("rcases h with h1 | h2"), "แยกกรณีของ ∨", c("rcases even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩"), "“กรณีที่ 1 … กรณีที่ 2 …”"],
  [c("rintro ⟨a, b⟩"), "intro แล้วแยกในบรรทัดเดียว", c("rintro x ⟨hA, hB⟩"), ""],
  [c("have h : P := by …"), "พิสูจน์ข้อเท็จจริงย่อยแล้วเก็บเป็น h", c("have h2 : 2 * x > 4 := by linarith"), "“จะได้ว่า … เพราะ …”"],
  [c("show P"), "ระบุเป้าหมายให้ชัด (ต้องเท่ากับเป้าหมายเดิมตามนิยาม)", c("show 2 ∣ n"), "“ต้องแสดงว่า …”"],
  [c("by_contra h"), "สมมติตรงข้ามกับเป้าหมาย เป้าหมายกลายเป็น False", c("by_contra hn"), "“สมมติ (เพื่อหาข้อขัดแย้ง)”"],
  [c("by_cases h : P"), "แยกกรณี P จริง / P เท็จ", c("by_cases h : n % 2 = 0"), "“พิจารณาสองกรณี”"],
  [c("exfalso"), "เปลี่ยนเป้าหมายเป็น False", c("exfalso"), "“จะแสดงว่าเกิดข้อขัดแย้ง”"],
  [c("contradiction"), "ปิดเมื่อสมมติฐานขัดกันชัด ๆ (เช่น hp กับ ¬p)", c("contradiction"), "“ขัดแย้ง”"],
  [c("induction n"), "อุปนัยบน n : ℕ ได้กรณี zero และ succ", c("induction n with\n| zero => simp\n| succ k ih => …"), "“ขั้นฐาน / ขั้นอุปนัย”"],
  [c("fin_cases x"), "แยกทุกค่าของ x : Fin n (หรือ x ใน Finset เล็ก)", c("fin_cases v"), "“ตรวจทุกกรณี”"],
  [c("rename_i a b"), "ตั้งชื่อตัวแปรที่เข้าถึงไม่ได้ (n✝)", c("rename_i k ih"), ""],
  [c("specialize h a"), "แทน ∀ ในสมมติฐานด้วยค่า a", c("specialize h 10"), "“โดยเฉพาะเมื่อ x = 10”"],
  [c("unfold f at h ⊢"), "เปิดนิยาม f ในสมมติฐาน h และเป้าหมาย", c("unfold IsEven at h"), "“ตามนิยาม …”"]
])}
<h3>2. แทนค่าและจัดรูป</h3>
${table(["คำสั่ง", "ทำอะไร", "ตัวอย่าง", "ข้อควรระวัง"], [
  [c("rw [h]"), "แทนด้านซ้ายของ h ด้วยด้านขวาในเป้าหมาย", c("rw [hk, hl]"), "ต้องเจอรูปซ้ายของ h ตรงตัว · " + c("rw [← h]") + " ย้อนทิศ · " + c("rw [h] at h2") + " ทำในสมมติฐาน"],
  [c("simp"), "ลดรูปด้วยกฎมาตรฐานจำนวนมาก", c("simp"), "อาจเปลี่ยนรูปมากเกินคาด ปิดเป้าหมายไม่ได้ก็ไม่ error ถ้ามีความคืบหน้า"],
  [c("simp only [l1, l2]"), "ลดรูปเฉพาะกฎที่ระบุ (ควบคุมได้)", c("simp only [Set.mem_inter_iff]"), "แนะนำกว่า simp เปล่าเมื่ออยากเห็นขั้นตอนชัด"],
  [c("simp at h"), "ลดรูปในสมมติฐาน", c("norm_num at h3"), "ถ้า h กลายเป็น False เป้าหมายปิดทันที"],
  [c("unfold"), "เปิดนิยาม", c("unfold Int.ModEq at h ⊢"), ""],
  [c("ext x"), "พิสูจน์เซต/ฟังก์ชันเท่ากันโดยเทียบทีละสมาชิก", c("ext x"), ""],
  [c("calc"), "เขียนสมการ/อสมการเป็นลูกโซ่", c("calc a = b := by …\n  _ = c := by …"), "เหมือนเขียนบนกระดาษทีละบรรทัด"]
])}
<h3>3. คำสั่งอัตโนมัติ (ปิดเป้าหมายประเภทเฉพาะ)</h3>
${table(["คำสั่ง", "ปิดเป้าหมายแบบไหน", "ใช้ไม่ได้เมื่อ"], [
  [c("rfl"), "สองข้างเท่ากันตามนิยาม/คำนวณตรง ๆ: <code>2 + 3 = 5</code>", "ต้องใช้สมบัติ เช่น การสลับที่"],
  [c("norm_num"), "คำนวณตัวเลข เศษส่วน <code>Nat.Prime 97</code>, <code>Nat.gcd</code>, อสมการของตัวเลข", "มีตัวแปรที่ต้องใช้สมมติฐาน"],
  [c("decide"), "ข้อความที่ตัดสินได้ด้วยการไล่ทุกกรณีจำกัด (ℕ, ℤ, Fin, Finset, Bool)", "ℝ (ไม่คำนวณได้), กรณีมากเกินไป"],
  [c("ring"), "สมการพหุนาม (สลับที่ จัดกลุ่ม กระจาย): <code>(a+b)^2 = a^2+2*a*b+b^2</code>", "ต้องใช้สมมติฐาน (ให้ rw ก่อน), อสมการ"],
  [c("field_simp"), "คูณตัวส่วนออก (ต้องรู้ว่าตัวส่วน ≠ 0)", "ไม่มีหลักฐานว่าตัวส่วน ≠ 0"],
  [c("omega"), "สมการ/อสมการเชิงเส้นของ ℕ ℤ รวมถึง <code>%</code> <code>/</code> ด้วยค่าคงที่ — ใช้สมมติฐานใน context ด้วย", "ℝ, คูณตัวแปรกันที่ต้องใช้สมบัติ"],
  [c("linarith"), "สมการ/อสมการเชิงเส้นของ ℝ ℚ (และ ℤ) จากสมมติฐาน", "ต้องคูณตัวแปร (x² > 1) — ลอง nlinarith"],
  [c("nlinarith"), "อสมการที่มีการคูณ/ยกกำลัง", "ยากเกินไป — ช่วยด้วยการให้ hint: <code>nlinarith [sq_nonneg (x - 1)]</code>"],
  [c("positivity"), "เป้าหมาย <code>0 ≤ e</code> หรือ <code>0 &lt; e</code>", ""],
  [c("tauto"), "สัจนิรันดร์ทางตรรกะ (∧ ∨ → ¬ ↔)", "มีตัวบ่งปริมาณ/เลขคณิต"],
  [c("exact?"), "ค้นหาทฤษฎีบทใน Mathlib ที่ปิดเป้าหมายได้ แล้วแนะนำโค้ด", "ไม่พบ — ลอง <code>apply?</code> หรือแยกเป้าหมายก่อน"]
])}
${tip("<b>เลือกคำสั่งคำนวณ:</b> ตัวเลขล้วน → <code>norm_num</code>/<code>decide</code> · สมการพหุนามไม่ใช้สมมติฐาน → <code>ring</code> · เชิงเส้นใช้สมมติฐาน: ℕ/ℤ → <code>omega</code>, ℝ/ℚ → <code>linarith</code>")}`
    },

    // ─────────────────────────────────────────────
    {
      id: "methods", title: "วิธีพิสูจน์บนกระดาษ → Lean", sub: "แม่แบบ (template) ของแต่ละวิธี",
      html: `
<p>แต่ละวิธีพิสูจน์ในรายวิชามีโครงใน Lean ที่ค่อนข้างตายตัว — ใช้แม่แบบนี้เป็นจุดเริ่มต้นแล้วเติมส่วน <code>sorry</code></p>
<h3>การพิสูจน์ตรง (Direct Proof): p → q</h3>
${code(`theorem direct (n : ℤ) (h : P n) : Q n := by
  -- 1. แยกสมมติฐาน (ถ้าเป็น ∃ / ∧)
  obtain ⟨k, hk⟩ := h
  -- 2. เสนอพยานของเป้าหมาย (ถ้าเป็น ∃)
  use sorry
  -- 3. แทนค่าแล้วคำนวณ
  rw [hk]
  ring`)}
<h3>การพิสูจน์โดยแย้งสลับที่ (Contrapositive): แสดง ¬q → ¬p แทน p → q</h3>
${code(`theorem contra (h : p) : q := by
  by_contra hq          -- สมมติ ¬q
  -- แสดงว่า ¬p จาก ¬q แล้วขัดกับ h
  have hnp : ¬ p := sorry
  exact hnp h`)}
<p>หรือใช้ ${c("contrapose! h")} ซึ่งสลับเป้าหมายกับสมมติฐาน h และกระจายนิเสธให้</p>
<h3>การพิสูจน์โดยข้อขัดแย้ง (Contradiction)</h3>
${code(`theorem contradiction_proof : ¬ P := by
  intro h               -- สมมติ P (เป้าหมายคือ False)
  sorry                 -- หาข้อขัดแย้ง: omega / linarith / exact hnp hp`)}
<h3>การพิสูจน์แยกกรณี (Proof by Cases)</h3>
${code(`theorem by_cases_proof (n : ℤ) : R n := by
  rcases even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · sorry   -- กรณี n = 2k
  · sorry   -- กรณี n = 2k + 1
-- หรือ by_cases h : n % 2 = 0`)}
<h3>อุปนัยเชิงคณิตศาสตร์ (Induction)</h3>
${code(`theorem induction_proof (n : ℕ) : P n := by
  induction n with
  | zero => sorry              -- ขั้นฐาน P 0
  | succ k ih => sorry         -- ขั้นอุปนัย: ih : P k ⊢ P (k + 1)
-- เริ่มที่ค่าอื่น: induction n, hn using Nat.le_induction`)}
<h3>พิสูจน์การมีอยู่ (∃) และตัวอย่างค้าน (Counterexample)</h3>
${code(`theorem exists_proof : ∃ n : ℕ, n * n = 49 := by
  use 7

theorem counterexample : ¬ ∀ n : ℕ, P n := by
  intro h
  have := h 3          -- ค่าที่ทำให้ P เป็นเท็จ
  norm_num at this     -- ได้ False`)}
<h3>ก็ต่อเมื่อ (↔) และเซตเท่ากัน</h3>
${code(`theorem iff_proof : P ↔ Q := by
  constructor
  · intro hp; sorry    -- (→)
  · intro hq; sorry    -- (←)

theorem set_eq (A B : Set α) : A = B := by
  ext x
  constructor
  · intro hx; sorry
  · intro hx; sorry`)}
<h3>การคำนวณ / การนับ</h3>
${code(`theorem compute : ((Finset.range 20).filter (fun n => n % 3 = 0)).card = 7 := by
  decide          -- หรือ norm_num, rfl`)}
${note("เมื่อ Lean ตรวจคำตอบเชิงคำนวณได้ด้วย <code>decide</code> คะแนนสำคัญอยู่ที่ <b>เหตุผลบนกระดาษ</b> ว่าได้ตัวเลขนั้นมาอย่างไร")}`
    },

    // ─────────────────────────────────────────────
    {
      id: "cases", title: "Case Study: เรียนจากตัวอย่างเต็ม", sub: "6 ตัวอย่างครอบคลุมวิธีพิสูจน์หลัก พร้อมสถานะ Infoview ทุกขั้น",
      html: `
<p>แต่ละ case study แสดงกระบวนการคิดตั้งแต่อ่านโจทย์ → วางแผนบนกระดาษ → แปลงเป็น Lean ทีละบรรทัด คอลัมน์ขวาคือสิ่งที่ Infoview แสดงจริงหลังรันบรรทัดนั้น (ได้จากการรันบน Lean 4 Web) ลองเปิดใน Lean 4 Web แล้วคลิกทีละบรรทัดเพื่อเทียบ</p>`,
      cases: true
    },

    // ─────────────────────────────────────────────
    {
      id: "check", title: "การตรวจงาน", sub: "รู้ได้อย่างไรว่าบทพิสูจน์ถูก — สำหรับผู้เรียนและผู้ตรวจ",
      html: `
<h3>Lean ตัดสินอย่างไร</h3>
${table(["สิ่งที่เห็น", "ความหมาย", "ผ่านหรือไม่"], [
  ["Infoview ขึ้น <b>No goals</b> ที่ท้ายบทพิสูจน์ และไม่มีเส้นใต้", "พิสูจน์ครบทุกเป้าหมาย", "✅ ผ่าน"],
  ["เส้นใต้ <b>สีแดง</b> / ข้อความ error", "มีขั้นผิด หรือเป้าหมายยังไม่หมด (<code>unsolved goals</code>)", "❌ ไม่ผ่าน"],
  ["คำเตือน <code>declaration uses `sorry`</code>", "ยังมีส่วนที่ข้ามไว้ด้วย <code>sorry</code>", "❌ ไม่ผ่าน"],
  ["คำเตือนอื่น (สีเหลือง) เช่น unused variable, linter", "ไม่กระทบความถูกต้อง — แต่ควรอ่าน", "✅ ผ่าน"],
  ["ข้อความ <code>Try this: …</code>", "คำแนะนำจาก <code>exact?</code> — คลิกเพื่อแทนที่", "ต้องแทนก่อน (exact? ทิ้งไว้ไม่ได้)"]
])}
${note("<b>Error เพียงจุดเดียวทำให้ทั้งทฤษฎีบทไม่ผ่าน</b> แม้ส่วนอื่นถูกหมด และ error อาจทำให้บรรทัดหลังจากนั้นถูกข้าม — แก้จากบนลงล่าง")}
<h3>ตรวจด้วย #print axioms (วิธีที่แน่นอนที่สุด)</h3>
<p>เพิ่มบรรทัดนี้ท้ายไฟล์ แล้วดูผลใน Infoview:</p>
${code(`#print axioms cs_sq_even`)}
${table(["ผล", "ความหมาย"], [
  [c("'cs_sq_even' depends on axioms: [propext, Classical.choice, Quot.sound]"), "✅ สมบูรณ์ — สามตัวนี้เป็นสัจพจน์มาตรฐานของคณิตศาสตร์ใน Lean"],
  [c("'cs_sub' does not depend on any axioms"), "✅ สมบูรณ์"],
  [c("… depends on axioms: [propext, sorryAx, …]"), "❌ มี <code>sorry</code> อยู่ข้างใน (หรือในทฤษฎีบทที่เรียกใช้)"],
  ["ชื่อสัจพจน์แปลก ๆ ที่ไม่ใช่สามตัวข้างบน", "❌ มีการประกาศ <code>axiom</code> เพิ่มเอง — ไม่ยอมรับ"]
])}
<h3>เช็กลิสต์ก่อนส่ง (ผู้เรียน)</h3>
<ol class="howto">
  <li>บรรทัด ${c("theorem …")} <b>เหมือนโจทย์ทุกตัวอักษร</b> — ห้ามแก้ข้อความที่ต้องพิสูจน์ ชื่อ หรือสมมติฐาน</li>
  <li>ไม่มี ${c("sorry")}, ${c("admit")}, ${c("axiom")} และไม่เหลือ ${c("exact?")}</li>
  <li>Infoview → All Messages ไม่มี error</li>
  <li>(แนะนำ) ${c("#print axioms ชื่อทฤษฎีบท")} ไม่มี <code>sorryAx</code> แล้วลบบรรทัดนี้ออกก่อนส่งก็ได้</li>
  <li>คัดลอก <b>ทั้งไฟล์</b> (รวม import และนิยามด้านบน) มาวางในช่องส่งคำตอบ</li>
</ol>
<h3>เว็บนี้ตรวจอะไรตอนกด “บันทึกว่าผ่านแล้ว”</h3>
<p>เว็บตรวจเบื้องต้นเท่านั้น (ไม่ได้รัน Lean): ไม่มีโค้ดว่าง, ไม่มี <code>sorry</code>/<code>admit</code>, และบรรทัดหัวทฤษฎีบทตรงกับโจทย์ — <b>ตัวตรวจจริงคือ Lean 4 Web</b> ดังนั้นต้องเห็น No goals ที่นั่นก่อนเสมอ ความคืบหน้าบันทึกในเบราว์เซอร์ของผู้เรียนเท่านั้น</p>
<h3>ขั้นตอนสำหรับผู้ตรวจ / ผู้สอน</h3>
<ol class="howto">
  <li>วางไฟล์ของผู้เรียนใน <a href="https://live.lean-lang.org/" target="_blank" rel="noopener">Lean 4 Web</a> (เวอร์ชัน Latest Mathlib)</li>
  <li>เทียบบรรทัด ${c("theorem")} กับโจทย์ต้นฉบับ (ชื่อ ตัวแปร สมมติฐาน เป้าหมาย) และตรวจว่านิยามด้านบน (เช่น ${c("IsEven")}) ไม่ถูกแก้</li>
  <li>เพิ่ม ${c("#print axioms ชื่อทฤษฎีบท")} ท้ายไฟล์ ผลต้องไม่มี <code>sorryAx</code> หรือสัจพจน์อื่นนอกจาก propext, Classical.choice, Quot.sound</li>
  <li>ตรวจว่าไม่มี error ใน All Messages</li>
  <li>ให้คะแนนส่วนบทพิสูจน์บนกระดาษแยก — Lean ยืนยันความถูกต้อง แต่ไม่ได้วัดความเข้าใจในการอธิบาย</li>
</ol>
${tip("ตรวจหลายข้อพร้อมกัน: รวมทุกทฤษฎีบทในไฟล์เดียว (นิยามซ้ำใส่ครั้งเดียว) แล้วเพิ่ม <code>#print axioms</code> ของทุกข้อท้ายไฟล์ — นับว่าทุกข้อได้ผลที่ไม่มี sorryAx")}`
    },

    // ─────────────────────────────────────────────
    {
      id: "errors", title: "อ่าน Error และแก้ไข", sub: "ข้อผิดพลาดที่พบบ่อย พร้อมข้อความจริงจาก Lean",
      html: `
<p>ทุกตัวอย่างด้านล่างรันจริงบน Lean 4 Web — ข้อความ error คัดลอกมาตามที่ Lean แสดง</p>
${[
  {
    t: "unsolved goals — ลืมพิสูจน์บางเป้าหมาย",
    bad: `theorem b4 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  exact hp`,
    msg: `unsolved goals

case right
p q : Prop
hp : p
hq : q
⊢ q`,
    fix: `  constructor
  · exact hp
  · exact hq`,
    why: "หลัง <code>constructor</code> มีสองเป้าหมาย ทำไปแค่ข้อเดียว — ข้อความบอกชัดว่าเหลือ <code>case right ⊢ q</code>"
  },
  {
    t: "Type mismatch — หลักฐานไม่ตรงกับเป้าหมาย",
    bad: `theorem b5 (p q : Prop) (hp : p) (hq : q) : q := by
  exact hp`,
    msg: `Type mismatch
  hp
has type
  p
but is expected to have type
  q`,
    fix: `  exact hq`,
    why: "<code>exact</code> ต้องการหลักฐานของเป้าหมายพอดี — อ่าน “has type” (สิ่งที่ให้) เทียบกับ “expected” (สิ่งที่ต้องการ)"
  },
  {
    t: "Unknown identifier — ชื่อผิด / ไม่มีอยู่",
    bad: `theorem b6 (a b : ℤ) (h : a ∣ b) : a ∣ 3 * b := by
  exact dvd_mul_lft h`,
    msg: `Unknown identifier \`dvd_mul_lft\``,
    fix: `  exact dvd_mul_of_dvd_right h 3   -- หาชื่อที่ถูกด้วย exact?`,
    why: "สะกดผิด หรือชื่อเปลี่ยนในเวอร์ชันใหม่ของ Mathlib — ใช้ <code>exact?</code> ให้ Lean หาให้"
  },
  {
    t: "rewrite failed — ไม่พบรูปที่จะแทน",
    bad: `theorem b3 (a b : ℕ) (h : a = b) : b + 0 = b := by
  rw [h]`,
    msg: `Tactic \`rewrite\` failed: Did not find an occurrence of the pattern
  a
in the target expression
  b + 0 = b`,
    fix: `  simp   -- หรือ rfl`,
    why: "<code>rw [h]</code> หา <b>ด้านซ้าย</b> ของ h (คือ <code>a</code>) ในเป้าหมาย แต่เป้าหมายไม่มี a — ถ้าต้องการแทน b ด้วย a ใช้ <code>rw [← h]</code>"
  },
  {
    t: "linarith failed — อสมการไม่เชิงเส้น",
    bad: `theorem b2 (x : ℝ) (h : x > 1) : x ^ 2 > 1 := by
  linarith`,
    msg: `linarith failed to find a contradiction

x : ℝ
h : x > 1
a✝ : x ^ 2 ≤ 1
⊢ False`,
    fix: `  nlinarith`,
    why: "<code>linarith</code> มองไม่เห็นความสัมพันธ์ระหว่าง x กับ x² — ใช้ <code>nlinarith</code> สำหรับการคูณ/ยกกำลัง"
  },
  {
    t: "omega could not prove the goal — ข้อความเป็นเท็จจริง ๆ",
    bad: `theorem b1 (n : ℕ) : n - 5 + 5 = n := by
  omega`,
    msg: `omega could not prove the goal:
a possible counterexample may satisfy the constraints
  0 ≤ a ≤ 4
where
 a := ↑n`,
    fix: `theorem b1 (n : ℕ) (h : n ≥ 5) : n - 5 + 5 = n := by
  omega`,
    why: "omega ให้ <b>ตัวอย่างค้าน</b>: n ∈ {0,…,4} ทำให้เท็จ เพราะการลบใน ℕ ไม่ติดลบ — ต้องเพิ่มเงื่อนไข n ≥ 5 (อย่าแก้โจทย์ของจริง! กรณีนี้แสดงว่าบนกระดาษเราลืมเงื่อนไข)"
  },
  {
    t: "decide failed — ใช้กับจำนวนจริงไม่ได้",
    bad: `theorem b7 : (2 : ℝ) / 4 = 1 / 2 := by
  decide`,
    msg: `Tactic \`decide\` failed to reduce
  @decide (2 / 4 = 1 / 2) ((2 / 4).decidableEq (1 / 2))
to \`true\` or \`false\`.
…reduction got stuck at
  Classical.choice ⋯`,
    fix: `  norm_num`,
    why: "จำนวนจริงคำนวณแบบไล่ค่าไม่ได้ — ใช้ <code>norm_num</code> กับ ℝ, ใช้ <code>decide</code> กับ ℕ ℤ Fin Finset"
  },
  {
    t: "introN failed — ไม่มีอะไรให้ intro",
    bad: `theorem b8 (n : ℕ) (h : n > 0) : n ≥ 1 := by
  intro x`,
    msg: `Tactic \`introN\` failed: There are no additional binders or \`let\` bindings in the goal to introduce

n : ℕ
h : n > 0
⊢ n ≥ 1`,
    fix: `  omega`,
    why: "<code>intro</code> ใช้ได้เฉพาะเป้าหมายที่ขึ้นต้นด้วย ∀ / → / ¬ — ตัวแปรและสมมติฐานในวงเล็บถูก intro ไว้แล้ว"
  },
  {
    t: "No goals to be solved — เขียนเกิน",
    bad: `theorem b9 (x : ℝ) : x + 0 = x := by
  simp
  ring`,
    msg: `No goals to be solved`,
    fix: `  simp`,
    why: "<code>simp</code> ปิดเป้าหมายไปแล้ว บรรทัดถัดไปจึงไม่มีอะไรให้ทำ — ลบบรรทัดที่เกิน"
  }
].map((e) => `<div class="example errcase">
  <div class="box-label">⚠️ ${e.t}</div>
  <div class="example-grid">
    <div><div class="col-label">โค้ดที่ผิด</div>${code(e.bad)}</div>
    <div><div class="col-label">Lean แสดง</div><pre class="code err"><code>${esc(e.msg)}</code></pre></div>
  </div>
  <p>${e.why}</p>
  <div class="col-label">แก้เป็น</div>${code(e.fix)}
</div>`).join("")}
<h3>กลยุทธ์เมื่อติด</h3>
<ol class="howto">
  <li><b>อ่านเป้าหมายใน Infoview</b> — ตอนนี้ต้องพิสูจน์อะไร มีสมมติฐานอะไรให้ใช้ ตัวนอกสุดคือสัญลักษณ์อะไร</li>
  <li><b>แบ่งเป็นขั้นเล็ก ๆ ด้วย have … := by sorry</b> — ตรวจว่าโครงทั้งหมดใช้ได้ก่อน แล้วค่อยเติมทีละ sorry</li>
  <li><b>ใช้ exact? / apply? / rw?</b> ค้นหาทฤษฎีบทจาก Mathlib</li>
  <li><b>#check ชื่อ</b> ดูว่าทฤษฎีบทต้องการสมมติฐานอะไร</li>
  <li><b>ลอง #eval</b> กับค่าตัวอย่าง — ถ้าข้อความเป็นเท็จสำหรับบางค่า Lean พิสูจน์ไม่ได้แน่นอน</li>
  <li><b>กลับไปที่กระดาษ</b> — ถ้าบทพิสูจน์บนกระดาษไม่ชัด Lean ก็ช่วยไม่ได้</li>
</ol>`
    },

    // ─────────────────────────────────────────────
    {
      id: "glossary", title: "อภิธานศัพท์", sub: "คำศัพท์ที่พบใน Lean และในเว็บนี้",
      html: table(["คำ", "ความหมาย"], [
        ["Proof assistant", "โปรแกรมที่ตรวจบทพิสูจน์ทางคณิตศาสตร์อย่างเข้มงวด เช่น Lean, Coq, Isabelle"],
        ["Mathlib", "คลังคณิตศาสตร์ของ Lean 4 (<code>import Mathlib</code>)"],
        ["Theorem / Lemma", "ข้อความที่พิสูจน์แล้ว มีชื่อใช้อ้างอิงต่อได้"],
        ["Goal (เป้าหมาย)", "สิ่งที่ยังต้องพิสูจน์ แสดงหลัง <code>⊢</code>"],
        ["Hypothesis (สมมติฐาน)", "ข้อเท็จจริงที่มีให้ใช้ แสดงเหนือ <code>⊢</code> เช่น <code>h : x &gt; 2</code>"],
        ["Context", "รายการตัวแปรและสมมติฐานทั้งหมดเหนือ ⊢"],
        ["Tactic", "คำสั่งในบทพิสูจน์ที่เปลี่ยนสถานะเป้าหมาย เช่น <code>intro</code>, <code>rw</code>"],
        ["Term", "นิพจน์/ค่า บทพิสูจน์แบบ term เช่น <code>⟨hp, hq⟩</code>, <code>h hp</code>"],
        ["Type (ชนิด)", "ประเภทของค่า เช่น ℕ, ℝ, Prop · <code>x : T</code> อ่านว่า x มีชนิด T"],
        ["Prop", "ชนิดของข้อความทางคณิตศาสตร์ ค่าของมันคือบทพิสูจน์"],
        ["Witness (พยาน)", "ค่าที่ใช้ยืนยัน ∃ เช่น k ใน n = 2k"],
        ["Definition (def)", "นิยามใหม่ เช่น <code>def IsEven …</code> — เปิดด้วย <code>unfold</code>"],
        ["Instance <code>[…]</code>", "สมบัติของชนิดที่ Lean หาเองได้ เช่น <code>[Fintype V]</code>, <code>[DecidableEq V]</code>"],
        ["Implicit argument <code>{…}</code>", "อาร์กิวเมนต์ที่ Lean เดาเอง ไม่ต้องใส่ตอนเรียก"],
        ["Coercion <code>↑</code>", "การแปลงชนิดอัตโนมัติ เช่น ℕ → ℝ"],
        ["Decidable", "ตัดสินจริง/เท็จได้ด้วยการคำนวณ — เงื่อนไขของ <code>decide</code> และ <code>filter</code>"],
        ["sorry", "คำที่ใช้ข้ามส่วนที่ยังไม่พิสูจน์ — Lean เตือน และงานไม่นับว่าเสร็จ"],
        ["axiom / sorryAx", "สัจพจน์ — <code>#print axioms</code> แสดงว่าบทพิสูจน์พึ่งอะไร sorryAx = มี sorry"],
        ["Kernel", "ส่วนตรวจขั้นสุดท้ายของ Lean ที่มีขนาดเล็กและเชื่อถือได้"],
        ["Infoview", "แผงด้านขวาของ Lean 4 Web แสดงเป้าหมายและข้อความ"],
        ["case &lt;ชื่อ&gt;", "ชื่อของเป้าหมายย่อย เช่น <code>case left</code>, <code>case succ</code>"],
        ["n✝ (inaccessible)", "ชื่อที่ Lean ตั้งให้และเรียกใช้ไม่ได้ — ตั้งชื่อใหม่ด้วย <code>rename_i</code>"],
        ["No goals", "ไม่มีเป้าหมายเหลือ = บทพิสูจน์สมบูรณ์"]
      ])
    }
  ];

  // ───────────── Case studies ─────────────
  const cases = [
    {
      title: "Case 1 · แย้งสลับที่ + ข้อขัดแย้ง: n² คู่ ⇒ n คู่",
      method: "Contrapositive / Contradiction",
      statement: R`ให้ $n \in \mathbb{Z}$ ถ้า $n^2$ เป็นจำนวนคู่ แล้ว $n$ เป็นจำนวนคู่`,
      think: [
        R`<b>อ่านโจทย์:</b> ตัวแปร $n \in \mathbb{Z}$ · สมมติฐาน $n^2$ คู่ · เป้าหมาย $n$ คู่`,
        R`<b>วางแผน:</b> พิสูจน์ตรงยาก (จาก $n^2 = 2m$ ไม่ได้ $n$ ตรง ๆ) จึงสมมติว่า $n$ <i>ไม่</i>คู่ แล้วหาข้อขัดแย้ง`,
        R`<b>บนกระดาษ:</b> สมมติ $n$ คี่ $n = 2k + 1$ จะได้ $$\begin{aligned}n^2 &= 4k^2 + 4k + 1 \\ &= 2(2k^2 + 2k) + 1\end{aligned}$$ เป็นคี่ ขัดกับ $n^2 = 2m$ ∎`
      ],
      prelude: PARITY,
      header: R`theorem cs_sq_even (n : ℤ) (h : IsEven (n ^ 2)) : IsEven n := by`,
      setup: "ตัวแปร <code>n : ℤ</code> สมมติฐาน <code>h</code> ใช้นิยาม <code>IsEven</code> ที่ประกาศไว้ด้านบนไฟล์ (พร้อมทฤษฎีบทช่วย <code>not_even_iff_odd</code>)",
      steps: [
        { code: "by_contra hn", explain: "“สมมติ (เพื่อหาข้อขัดแย้ง) ว่า n ไม่เป็นจำนวนคู่” — เป้าหมายกลายเป็น <code>False</code>" },
        { code: "rw [not_even_iff_odd] at hn", explain: "“ไม่คู่ ก็คือ คี่” — เขียน <code>hn</code> ใหม่ด้วยทฤษฎีบทช่วย" },
        { code: "obtain ⟨k, hk⟩ := hn", explain: "“ให้ n = 2k + 1”" },
        { code: "obtain ⟨m, hm⟩ := h", explain: "“ให้ n² = 2m”" },
        { code: "rw [hk] at hm", explain: "แทน n ใน <code>hm</code> ได้ (2k + 1)² = 2m" },
        { code: "have h2 : 2 * m = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [← hm]; ring", explain: "“2m = (2k+1)² = 2(2k² + 2k) + 1” — ใช้ hm ย้อนทิศแล้วกระจายด้วย ring" },
        { code: "omega", explain: "“ซ้ายคู่ ขวาคี่ ขัดแย้ง” — omega มอง k² เป็นตัวแปรหนึ่งตัว แล้วเห็นว่า 2m = 2j + 1 เป็นไปไม่ได้" }
      ]
    },
    {
      title: "Case 2 · อุปนัย: n + 1 ≤ 2ⁿ",
      method: "Mathematical Induction",
      statement: R`สำหรับทุก $n \in \mathbb{N}$: $n + 1 \le 2^n$`,
      think: [
        R`<b>ขั้นฐาน</b> $n = 0$: $$\begin{aligned}1 &\le 2^0 \\ &= 1\end{aligned}$$ จริง`,
        R`<b>ขั้นอุปนัย:</b> สมมติ $k + 1 \le 2^k$ (IH) ต้องการ $$\begin{aligned}k + 2 &\le 2^{k+1} \\ &= 2 \cdot 2^k\end{aligned}$$`,
        R`จาก IH: $$\begin{aligned}2 \cdot 2^k &\ge 2(k + 1) \\ &= 2k + 2 \\ &\ge k + 2\end{aligned}$$ ∎`
      ],
      header: R`theorem cs_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by`,
      setup: "ตัวแปรจำนวนนับ <code>n</code> — โจทย์รูป “สำหรับทุก n ∈ ℕ” เหมาะกับอุปนัย",
      steps: [
        { code: "induction n", explain: "แบ่งเป็นขั้นฐาน (<code>zero</code>) และขั้นอุปนัย (<code>succ</code>)" },
        { code: "· simp", explain: "ขั้นฐาน: 0 + 1 ≤ 2⁰ — simp คำนวณให้" },
        { code: "rename_i k ih", explain: "ตั้งชื่อ k และสมมติฐานอุปนัย ih : k + 1 ≤ 2^k" },
        { code: "rw [pow_succ]", explain: "2^(k+1) = 2^k · 2" },
        { code: "omega", explain: "“2^k · 2 ≥ 2(k+1) ≥ k + 2” — omega มอง 2^k เป็นตัวแปร แล้วใช้ ih" }
      ]
    },
    {
      title: "Case 3 · เซต: สับเซตคงอยู่เมื่ออินเตอร์เซกต์",
      method: "Direct Proof (element chasing)",
      statement: R`ถ้า $A \subseteq B$ แล้ว $A \cap C \subseteq B \cap C$`,
      think: [
        R`<b>วิธีมาตรฐาน “ไล่สมาชิก”:</b> ให้ $x \in A \cap C$ แสดงว่า $x \in B \cap C$`,
        R`$x \in A$ และ $x \in C$ · จาก $A \subseteq B$ ได้ $x \in B$`,
        R`ดังนั้น $x \in B$ และ $x \in C$ ∎`
      ],
      header: R`theorem cs_sub {α : Type*} (A B C : Set α) (hAB : A ⊆ B) : A ∩ C ⊆ B ∩ C := by`,
      setup: "<code>hAB : A ⊆ B</code> เป็นฟังก์ชัน: ให้ <code>hxA : x ∈ A</code> จะได้ <code>hAB hxA : x ∈ B</code>",
      steps: [
        { code: "intro x hx", explain: "“ให้ x ∈ A ∩ C”" },
        { code: "obtain ⟨hxA, hxC⟩ := hx", explain: "“จะได้ x ∈ A และ x ∈ C”" },
        { code: "exact ⟨hAB hxA, hxC⟩", explain: "“x ∈ B (จาก A ⊆ B) และ x ∈ C” — ประกอบ ∧ ด้วย ⟨ , ⟩" }
      ]
    },
    {
      title: "Case 4 · มีเพียงตัวเดียว (∃!)",
      method: "Existence and Uniqueness",
      statement: R`มีจำนวนจริง $x$ เพียงตัวเดียวที่ $2x + 3 = 7$`,
      think: [
        R`<b>มีอยู่:</b> $x = 2$ ใช้ได้เพราะ $2 \cdot 2 + 3 = 7$`,
        R`<b>เพียงตัวเดียว:</b> ถ้า $2y + 3 = 7$ แล้ว $y = 2$ ∎`
      ],
      header: R`theorem cs_unique : ∃! x : ℝ, 2 * x + 3 = 7 := by`,
      setup: "<code>∃! x, P x</code> หมายถึง มี x ที่ P x และทุก y ที่ P y ต้องเท่ากับ x",
      steps: [
        { code: "use 2", explain: "“เลือก x = 2” — เหลือสองส่วน: 2 ใช้ได้ และไม่มีตัวอื่น" },
        { code: "constructor", explain: "แยกสองส่วน" },
        { code: "· norm_num", explain: "มีอยู่: 2 · 2 + 3 = 7" },
        { code: "· intro y hy\n  linarith", explain: "เพียงตัวเดียว: ให้ y กับ hy : 2y + 3 = 7 แล้ว linarith ได้ y = 2" }
      ]
    },
    {
      title: "Case 5 · หักล้างด้วยตัวอย่างค้าน",
      method: "Counterexample",
      statement: R`ข้อความ “$2^n + 1$ เป็นจำนวนเฉพาะสำหรับทุก $n \in \mathbb{N}$” เป็นเท็จ`,
      think: [
        R`ลองค่าเล็ก ๆ: $n = 0, 1, 2$ ได้ $2, 3, 5$ (จำนวนเฉพาะ) แต่ $n = 3$: $$\begin{aligned}2^3 + 1 &= 9 \\ &= 3 \cdot 3\end{aligned}$$`,
        R`ตัวอย่างค้านเพียงตัวเดียวพอสำหรับหักล้าง ∀ ∎`
      ],
      header: R`theorem cs_counter : ¬ ∀ n : ℕ, Nat.Prime (2 ^ n + 1) := by`,
      setup: "เป้าหมายเป็น ¬(∀ …) — สมมติว่า ∀ จริง แล้วแทนค่าตัวอย่างค้านให้เกิดข้อขัดแย้ง",
      steps: [
        { code: "intro h", explain: "“สมมติว่าเป็นจริงทุก n”" },
        { code: "have h3 := h 3", explain: "แทน n = 3: ได้ h3 : Nat.Prime (2³ + 1)" },
        { code: "norm_num at h3", explain: "คำนวณ 2³ + 1 = 9 และ 9 ไม่เป็นจำนวนเฉพาะ — h3 กลายเป็น False จึงปิดเป้าหมาย" }
      ]
    },
    {
      title: "Case 6 · แยกกรณี: n(n + 1) เป็นจำนวนคู่",
      method: "Proof by Cases",
      statement: R`สำหรับทุก $n \in \mathbb{Z}$: $n(n + 1)$ เป็นจำนวนคู่`,
      think: [
        R`ทุกจำนวนเต็มเป็นคู่หรือคี่ แยกสองกรณี`,
        R`$n = 2k$: $n(n+1) = 2 \cdot k(2k + 1)$`,
        R`$n = 2k + 1$: $$\begin{aligned}n(n+1) &= (2k+1)(2k+2) \\ &= 2 \cdot (2k+1)(k+1)\end{aligned}$$ ∎`
      ],
      prelude: PARITY,
      header: R`theorem cs_cases (n : ℤ) : IsEven (n * (n + 1)) := by`,
      setup: "ใช้ทฤษฎีบทช่วย <code>even_or_odd n : IsEven n ∨ IsOdd n</code> แยกกรณี",
      steps: [
        { code: "rcases even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩", explain: "แยกกรณีและดึงพยานพร้อมกัน: (inl) hk : n = 2k · (inr) hk : n = 2k + 1" },
        { code: "· use k * (2 * k + 1)\n  rw [hk]\n  ring", explain: "กรณี n คู่: เลือก k(2k + 1) แทน n แล้วกระจาย" },
        { code: "· use (2 * k + 1) * (k + 1)\n  rw [hk]\n  ring", explain: "กรณี n คี่: เลือก (2k + 1)(k + 1)" }
      ]
    }
  ];


  // ───────────── หน้าจอจำลอง: คี่ × คี่ = คี่ (ข้อความทั้งหมดได้จากการรันจริงบน Lean 4 Web) ─────────────
  // คอมเมนต์ท้ายบรรทัด (-- …) บอกว่าบรรทัดนั้นตรงกับประโยคใดในบทพิสูจน์บนกระดาษ
  const HEAD = ["import Mathlib", "",
    "def IsOdd (n : ℤ) : Prop := ∃ k, n = 2 * k + 1   -- นิยาม: n เป็นจำนวนคี่ ⇔ มีจำนวนเต็ม k ที่ n = 2k + 1",
    "-- ทฤษฎีบท: ให้ a, b ∈ ℤ ถ้า a และ b เป็นจำนวนคี่ แล้ว ab เป็นจำนวนคี่",
    "theorem odd_mul_odd (a b : ℤ) (ha : IsOdd a) (hb : IsOdd b) : IsOdd (a * b) := by"];
  const P = [
    "  obtain ⟨k, hk⟩ := ha      -- “เนื่องจาก a เป็นจำนวนคี่ จะมีจำนวนเต็ม k ที่ a = 2k + 1” (ใช้นิยามกับสมมติฐาน)",
    "  obtain ⟨l, hl⟩ := hb      -- “ในทำนองเดียวกัน มีจำนวนเต็ม l ที่ b = 2l + 1”",
    "  use 2 * k * l + k + l     -- “เลือก m = 2kl + k + l จะแสดงว่า ab = 2m + 1” (ตามนิยามของจำนวนคี่)",
    "  rw [hk, hl]               -- “แทนค่า a และ b: ab = (2k + 1)(2l + 1)”",
    "  ring                      -- “กระจาย (2k + 1)(2l + 1) แล้วได้ 2(2kl + k + l) + 1” จึงเป็นจำนวนคี่ ∎"];
  const S = {
    g0: "a b : ℤ\nha : IsOdd a\nhb : IsOdd b\n⊢ IsOdd (a * b)",
    g1: "a b : ℤ\nhb : IsOdd b\nk : ℤ\nhk : a = 2 * k + 1\n⊢ IsOdd (a * b)",
    g2: "a b k : ℤ\nhk : a = 2 * k + 1\nl : ℤ\nhl : b = 2 * l + 1\n⊢ IsOdd (a * b)",
    g3: "case h\na b k : ℤ\nhk : a = 2 * k + 1\nl : ℤ\nhl : b = 2 * l + 1\n⊢ a * b = 2 * (2 * k * l + k + l) + 1",
    g4: "case h\na b k : ℤ\nhk : a = 2 * k + 1\nl : ℤ\nhl : b = 2 * l + 1\n⊢ (2 * k + 1) * (2 * l + 1) = 2 * (2 * k * l + k + l) + 1",
    bad: "case h\na b k : ℤ\nhk : a = 2 * k + 1\nl : ℤ\nhl : b = 2 * l + 1\n⊢ a * b = 1 + k * 2 + k * l * 4 + l * 2"
  };
  const unsolved = (g) => ({ pos: "5:79", kind: "error", text: "unsolved goals\n\n" + g });
  const demo = {
    frames: [
      {
        title: "เปิดโจทย์", lines: [...HEAD, "  sorry                     -- ยังไม่ได้พิสูจน์ (ลบออกแล้วเขียนบทพิสูจน์แทน)"], cursor: 6, marks: { 5: "warn" }, goal: S.g0,
        msgs: [{ pos: "5:8", kind: "warning", text: "declaration uses `sorry`" }],
        explain: "กด <b>เปิดใน Lean 4 Web</b> จากหน้าโจทย์ ได้ไฟล์ที่มี <code>sorry</code> แทนบทพิสูจน์ — ชื่อทฤษฎีบทมีเส้นใต้สีเหลือง (คำเตือนว่ายังใช้ sorry)",
        look: "คลิกที่บรรทัด <code>sorry</code> แล้วอ่าน Infoview: มีจำนวนเต็ม <code>a b</code> สมมติฐาน <code>ha hb</code> (คี่ทั้งคู่) และเป้าหมาย <code>⊢ IsOdd (a * b)</code> — ตรงกับโจทย์ ให้วางแผนบนกระดาษก่อนพิมพ์"
      },
      {
        title: "ดึง k จาก ha", lines: [...HEAD, P[0]], cursor: 6, marks: { 5: "err" }, goal: S.g1, msgs: [unsolved(S.g1)],
        explain: "ลบ <code>sorry</code> แล้วพิมพ์ <code>obtain ⟨k, hk⟩ := ha</code> — “เนื่องจาก a เป็นจำนวนคี่ จึงมี k ที่ a = 2k + 1”",
        look: "<code>ha</code> หายไป มี <code>k : ℤ</code> และ <code>hk : a = 2 * k + 1</code> เข้ามาแทน · เส้นแดงที่ <code>by</code> (unsolved goals) <b>เป็นเรื่องปกติ</b> ระหว่างที่ยังเขียนไม่เสร็จ"
      },
      {
        title: "ดึง l จาก hb", lines: [...HEAD, P[0], P[1]], cursor: 7, marks: { 5: "err" }, goal: S.g2, msgs: [unsolved(S.g2)],
        explain: "<code>obtain ⟨l, hl⟩ := hb</code> — “และมี l ที่ b = 2l + 1”",
        look: "ตอนนี้มีข้อมูลครบ: <code>hk</code> และ <code>hl</code> · เป้าหมายยังเป็น <code>IsOdd (a * b)</code> ซึ่งตามนิยามคือ ∃ m, a·b = 2m + 1 จึงต้องเสนอ m"
      },
      {
        title: "เสนอพยาน", lines: [...HEAD, P[0], P[1], P[2]], cursor: 8, marks: { 5: "err" }, goal: S.g3, msgs: [unsolved(S.g3)],
        explain: "<code>use 2 * k * l + k + l</code> — “เลือก m = 2kl + k + l” (ได้จากการกระจายบนกระดาษ)",
        look: "เป้าหมายเปลี่ยนเป็นสมการ <code>⊢ a * b = 2 * (2 * k * l + k + l) + 1</code> และมีชื่อ <code>case h</code> · สิ่งที่เหลือคือพีชคณิต"
      },
      {
        title: "ลองผิด: ring เลย", lines: [...HEAD, P[0], P[1], P[2], "  ring                      -- (ผิด) กระจายทันทีโดยยังไม่แทน a, b"], cursor: 9, marks: { 5: "err", 9: "info" }, goal: S.bad, mistake: true,
        msgs: [unsolved(S.bad),
          { pos: "9:2", kind: "info", text: "Try this:\n  [apply] ring_nf\n\nThe `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form." }],
        explain: "⚠️ <b>ตัวอย่างความผิดพลาดที่พบบ่อย:</b> ถ้าพิมพ์ <code>ring</code> ทันที Lean ปิดเป้าหมายไม่ได้",
        look: "<code>ring</code> จัดรูปขวาได้ <code>1 + k * 2 + k * l * 4 + l * 2</code> แต่ฝั่งซ้ายยังเป็น <code>a * b</code> เพราะ ring <b>ไม่ใช้สมมติฐาน</b> (ไม่รู้ว่า a = 2k + 1) — ต้องแทนค่าก่อน จึงลบบรรทัดนี้ออก"
      },
      {
        title: "แทน a และ b", lines: [...HEAD, P[0], P[1], P[2], P[3]], cursor: 9, marks: { 5: "err" }, goal: S.g4, msgs: [unsolved(S.g4)],
        explain: "<code>rw [hk, hl]</code> — “แทน a = 2k + 1 และ b = 2l + 1”",
        look: "ฝั่งซ้ายกลายเป็น <code>(2 * k + 1) * (2 * l + 1)</code> ไม่มี a, b เหลือ — เป็นสมการพหุนามล้วน เหมาะกับ <code>ring</code>"
      },
      {
        title: "กระจายพหุนาม", lines: [...HEAD, ...P], cursor: 10, marks: {}, goal: "No goals", msgs: [],
        explain: "<code>ring</code> — “กระจายทั้งสองข้างแล้วได้เท่ากัน” ∎",
        look: "Infoview ขึ้น <b>No goals</b> เส้นแดงที่ <code>by</code> หายไป และ All Messages ว่าง = <b>บทพิสูจน์สมบูรณ์</b>"
      },
      {
        title: "ตรวจงานแล้วส่ง", lines: [...HEAD, ...P, "", "#print axioms odd_mul_odd   -- ตรวจว่าบทพิสูจน์ไม่พึ่ง sorry"], cursor: 12, marks: { 12: "info" }, goal: null,
        msgs: [{ pos: "12:0", kind: "info", text: "'odd_mul_odd' depends on axioms: [propext]" }],
        explain: "(ไม่บังคับ) เพิ่ม <code>#print axioms odd_mul_odd</code> ท้ายไฟล์เพื่อยืนยัน",
        look: "ผลไม่มี <code>sorryAx</code> → ผ่านแน่นอน · จากนั้น <kbd>Ctrl</kbd>+<kbd>A</kbd> คัดลอกทั้งไฟล์ ไปวางในช่อง <b>ส่งคำตอบ</b> ของหน้าโจทย์ แล้วกด “บันทึกว่าผ่านแล้ว”"
      }
    ]
  };

  window.GUIDE = { sections, cases, demo };
})();
