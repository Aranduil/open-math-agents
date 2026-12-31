import OMAReductions.R_Arxiv_1207_5099_conjecture_R3
import Mathlib

-- Credit: @Qwert-ly

/-!
# H2 for the subprime Fibonacci reduction

This file proves `OMA.R_Arxiv_1207_5099_conjecture_R3.H2` using a finite
residue certificate modulo 30 together with telescoping height and mass bounds.
-/

section

open Arxiv.«1207.5099»

-- Each row is indexed by the first residue. Read the columns from the
-- right, with twelve digits per column, four each for A, B and P.
private def packedRow (x : ℕ) : ℕ :=
  if x < 15 then
    if x < 7 then
      if x < 3 then
        if x < 1 then
          184826381541100218481000100014621000100218481000100020661000100014291000184826381541100218481000100014621000100016861000184826381541100014291000184826381541100218481000100012871000100218481000184826381541100014291000184826381541100016861000100014621000100218481000184826381541100014291000100020661000100218481000100014621000100218481000184826381541100013081000
        else
          if x < 2 then
            140230511632200428501776100022031059100024241000116928101449100021751000167031832052177225631624185540552515100028931292111121791059177829142118100021791059170724981455132528961632100024241088102718171000157423641455160330701830157423641455191442232820100024241000101424141182205734192243173333032300100025971000105820911218101230011449100023371059208635472243
          else
            241235212375120028121581157125101536109121471188115627261534102923911122100019901000102122341118183127841729146133801938100021591000120028951370172325141541114520931000203930342173139232991728100022411116107225811252251738372986115527061411211631482436133627591632111326261368100016401000202329332243124529171773100014561000100023561122106925351220104325041122
      else
        if x < 5 then
          if x < 4 then
            120623151188278446913456100016431000157424241455112119221122100022241000121424811332100024241000100015971000292148403875120623151188100020381000130626761674157424241455100016001000303450234345121424811332100024951000118719871055292148403875100017771000278446913456130626761674100020381000112119221122303450234345100015971000100024241000118719871055100021561000
          else
            111326261368139232991728183127841729120028121581202329332243107225811252100021591000109121471188100014561000115527061411172325141541102923911122106925351220133627591632203930342173102122341118241235212375100016401000100022411116146133801938157125101536124529171773251738372986120028951370115627261534100023561122211631482436114520931000100019901000104325041122
        else
          if x < 6 then
            112727111293100028351182198643843161207629561991100015331000214336522503112727111293100028351182198643843161100025031000115225581541214336522503112727111293100028351182100017141000207629561991115225581541214336522503112727111293100023361000198643843161207629561991115225581541214336522503100017801000100028351182198643843161207629561991115225581541100018781000
          else
            100019901000111220611151100015641000103819181000214430341882100014531000143722491455115321381290100017381000100818781000100019901000100013651000172326011541103819181000100016751000107819921116143722491455100014091000190927101720100818781000100013931000111220611151172326011541100014781000214430341882107819921116100016141000115321381290190927101720100013691000
    else
      if x < 11 then
        if x < 9 then
          if x < 8 then
            100021791059100025971000185540552515100024241000116928101449157423641455140230511632170724981455105820911218100028931292101424141182100021751000160330701830200428501776132528961632101230011449111121791059205734192243167031832052157423641455100022031059100024241088100023371059177829142118173333032300177225631624191442232820100024241000102718171000208635472243
          else
            251738372986102122341118100014561000139232991728115627261534100016401000172325141541120028121581211631482436146133801938106925351220107225811252100019901000124529171773203930342173109121471188111326261368120028951370241235212375115527061411183127841729100023561122100022411116102923911122202329332243114520931000157125101536133627591632100021591000104325041122
        else
          if x < 10 then
            121424811332157424241455100017771000100024241000112119221122100020381000118719871055303450234345100016431000292148403875121424811332100020381000120623151188100024241000100016001000278446913456118719871055100022241000130626761674292148403875100015971000157424241455120623151188100024951000112119221122278446913456100015971000303450234345130626761674100021561000
          else
            100019901000151735072173196229211939110125481258100020661000100020251059100019901000151735072173196229211939100014271000242736952663100020251059100019901000151735072173100014041000110125481258242736952663100020251059100019901000100016081000196229211939110125481258242736952663100020251059100022641000151735072173196229211939110125481258242736952663100016081000
      else
        if x < 13 then
          if x < 12 then
            111121791059100024241000100022031059170724981455173333032300100021751000102718171000101230011449185540552515157423641455140230511632177829142118101424141182100024241000132528961632100025971000167031832052157423641455100023371059100028931292191442232820200428501776100021791059205734192243116928101449100024241088105820911218177225631624160330701830208635472243
          else
            172326011541107819921116100017381000111220611151214430341882100014091000100019901000103819181000100016141000100818781000172326011541100014531000190927101720111220611151100016751000115321381290100019901000100014781000143722491455100818781000100015641000107819921116190927101720100013651000214430341882115321381290100013931000103819181000143722491455100013691000
        else
          if x < 14 then
            167031832052170724981455191442232820101230011449116928101449177829142118160330701830100025971000100022031059100028931292102718171000205734192243140230511632177225631624132528961632100024241000100023371059100021751000100021791059157423641455105820911218100024241000111121791059157423641455173333032300200428501776185540552515100024241088101424141182208635472243
          else
            172325141541124529171773183127841729133627591632115627261534107225811252241235212375114520931000100014561000146133801938111326261368102923911122251738372986120028121581203930342173100023561122100021591000100016401000100019901000115527061411157125101536139232991728106925351220120028951370202329332243102122341118211631482436109121471188100022411116104325041122
  else
    if x < 22 then
      if x < 18 then
        if x < 16 then
          125925791493198833502243100016701000198833502243100017141000100020481000125925791493198833502243100016701000100023361000125925791493100020481000125925791493198833502243100014861000198833502243125925791493100020481000125925791493100023361000100016701000198833502243125925791493100020481000100017141000198833502243100016701000198833502243125925791493100017591000
        else
          if x < 17 then
            100022411116109121471188211631482436102122341118202329332243120028951370106925351220139232991728157125101536115527061411100019901000100016401000100021591000100023561122203930342173120028121581251738372986102923911122111326261368146133801938100014561000114520931000241235212375107225811252115627261534133627591632183127841729124529171773172325141541104325041122
          else
            101424141182100024241088185540552515200428501776173333032300157423641455111121791059100024241000105820911218157423641455100021791059100021751000100023371059100024241000132528961632177225631624140230511632205734192243102718171000100028931292100022031059100025971000160330701830177829142118116928101449101230011449191442232820170724981455167031832052208635472243
      else
        if x < 20 then
          if x < 19 then
            143722491455103819181000100013931000115321381290214430341882100013651000190927101720107819921116100015641000100818781000143722491455100014781000100019901000115321381290100016751000111220611151190927101720100014531000172326011541100818781000100016141000103819181000100019901000100014091000214430341882111220611151100017381000107819921116172326011541100013691000
          else
            160330701830177225631624105820911218100024241088116928101449205734192243100021791059200428501776191442232820100028931292100023371059157423641455167031832052100025971000132528961632100024241000101424141182177829142118140230511632157423641455185540552515101230011449102718171000100021751000173333032300170724981455100022031059100024241000111121791059208635472243
        else
          if x < 21 then
            242736952663110125481258196229211939151735072173100022641000100020251059242736952663110125481258196229211939100016081000100019901000100020251059242736952663110125481258100014041000151735072173100019901000100020251059242736952663100014271000196229211939151735072173100019901000100020251059100020661000110125481258196229211939151735072173100019901000100016081000
          else
            130626761674303450234345100015971000278446913456112119221122100024951000120623151188157424241455100015971000292148403875130626761674100022241000118719871055278446913456100016001000100024241000120623151188100020381000121424811332292148403875100016431000303450234345118719871055100020381000112119221122100024241000100017771000157424241455121424811332100021561000
    else
      if x < 26 then
        if x < 24 then
          if x < 23 then
            100021591000133627591632157125101536114520931000202329332243102923911122100022411116100023561122183127841729115527061411241235212375120028951370111326261368109121471188203930342173124529171773100019901000107225811252106925351220146133801938211631482436120028121581172325141541100016401000115627261534139232991728100014561000102122341118251738372986104325041122
          else
            102718171000100024241000191442232820177225631624173333032300177829142118100023371059100024241088100022031059157423641455167031832052205734192243111121791059101230011449132528961632200428501776160330701830100021751000101424141182100028931292105820911218170724981455140230511632157423641455116928101449100024241000185540552515100025971000100021791059208635472243
        else
          if x < 25 then
            190927101720115321381290100016141000107819921116214430341882100014781000172326011541111220611151100013931000100818781000190927101720100014091000143722491455107819921116100016751000103819181000172326011541100013651000100019901000100818781000100017381000115321381290143722491455100014531000214430341882103819181000100015641000111220611151100019901000100013691000
          else
            115225581541207629561991198643843161100028351182100017801000214336522503115225581541207629561991198643843161100023361000112727111293214336522503115225581541207629561991100017141000100028351182112727111293214336522503115225581541100025031000198643843161100028351182112727111293214336522503100015331000207629561991198643843161100028351182112727111293100018781000
      else
        if x < 28 then
          if x < 27 then
            100019901000114520931000211631482436100023561122115627261534120028951370251738372986124529171773157125101536146133801938100022411116100016401000241235212375102122341118203930342173133627591632106925351220102923911122172325141541115527061411100014561000109121471188100021591000107225811252202329332243120028121581183127841729139232991728111326261368104325041122
          else
            118719871055100024241000100015971000303450234345112119221122100020381000130626761674278446913456100017771000292148403875118719871055100024951000121424811332303450234345100016001000157424241455130626761674100020381000120623151188292148403875100015971000100024241000121424811332100022241000112119221122157424241455100016431000278446913456120623151188100021561000
        else
          if x < 29 then
            106925351220100023561122100014561000124529171773202329332243100016401000111326261368133627591632211631482436115527061411251738372986107225811252100022411116139232991728203930342173114520931000172325141541120028951370100021591000146133801938183127841729102122341118100019901000102923911122115627261534109121471188157125101536120028121581241235212375104325041122
          else
            100023371059101230011449105820911218100025971000173333032300205734192243101424141182100024241000191442232820157423641455160330701830157423641455102718171000100024241088132528961632170724981455100021791059177829142118111121791059100028931292185540552515177225631624167031832052100021751000116928101449100024241000100022031059200428501776140230511632208635472243

private def cell (x y : ℕ) : ℕ := packedRow x / 10 ^ (12 * y) % 1000000000000
private def coeffA (x y : ℕ) : ℕ := cell x y / 100000000
private def coeffB (x y : ℕ) : ℕ := cell x y / 10000 % 10000
private def weightP (x y : ℕ) : ℕ := cell x y % 10000

-- Upper envelope of 7 A(y,z) + B(y,z) over odd z.
private def capRow (y : ℕ) : ℕ :=
  176212145611818214561828618042176212145611818206841762118042176212145611392214561762118042176212068411818214561762118042182862145611818214561762115574
    / 10 ^ (5 * y) % 100000

private def prevRes (d y z : ℕ) : ℕ := (d * z % 30 + 30 - y) % 30

private def EdgeOK (x y z d : ℕ) : Prop :=
  200 * coeffB y z ≤ 253 * d * coeffA x y ∧
  200 * (d * coeffA y z + coeffB y z) ≤ 253 * d * coeffB x y ∧
  291 * weightP y z ≤ 200 * d * weightP x y

private def EntryOK (y z : ℕ) : Prop :=
  (1000 ≤ coeffA y z ∧ 1000 ≤ coeffB y z ∧ coeffB y z ≤ 6000 ∧
    1000 ≤ weightP y z ∧ weightP y z ≤ 4810) ∧
  ((y + z) % 2 = 1 → 200 * capRow z ≤ 253 * 7 * coeffB y z) ∧
  EdgeOK (prevRes 2 y z) y z 2 ∧
  (z % 2 = 1 →
    7 * coeffA y z + coeffB y z ≤ capRow y ∧
    EdgeOK (prevRes 3 y z) y z 3 ∧
    EdgeOK (prevRes 5 y z) y z 5 ∧
    (z % 3 ≠ 0 → z % 5 ≠ 0 → EdgeOK (prevRes 1 y z) y z 1))

private instance entryDec (y z : ℕ) : Decidable (EntryOK y z) := by
  unfold EntryOK EdgeOK
  infer_instance

private def scanRow (y : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => scanRow y n && decide (EntryOK y n)

private theorem scan_sound (y n : ℕ) (h : scanRow y n = true) :
    ∀ z < n, EntryOK y z := by
  induction n with
  | zero => intro z hz; omega
  | succ n ih =>
    rw [scanRow, Bool.and_eq_true] at h
    intro z hz
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with e | e
    · subst z
      exact of_decide_eq_true h.2
    · exact ih h.1 z e

private theorem checked0 : scanRow 0 30 = true := by decide +kernel
private theorem checked1 : scanRow 1 30 = true := by decide +kernel
private theorem checked2 : scanRow 2 30 = true := by decide +kernel
private theorem checked3 : scanRow 3 30 = true := by decide +kernel
private theorem checked4 : scanRow 4 30 = true := by decide +kernel
private theorem checked5 : scanRow 5 30 = true := by decide +kernel
private theorem checked6 : scanRow 6 30 = true := by decide +kernel
private theorem checked7 : scanRow 7 30 = true := by decide +kernel
private theorem checked8 : scanRow 8 30 = true := by decide +kernel
private theorem checked9 : scanRow 9 30 = true := by decide +kernel
private theorem checked10 : scanRow 10 30 = true := by decide +kernel
private theorem checked11 : scanRow 11 30 = true := by decide +kernel
private theorem checked12 : scanRow 12 30 = true := by decide +kernel
private theorem checked13 : scanRow 13 30 = true := by decide +kernel
private theorem checked14 : scanRow 14 30 = true := by decide +kernel
private theorem checked15 : scanRow 15 30 = true := by decide +kernel
private theorem checked16 : scanRow 16 30 = true := by decide +kernel
private theorem checked17 : scanRow 17 30 = true := by decide +kernel
private theorem checked18 : scanRow 18 30 = true := by decide +kernel
private theorem checked19 : scanRow 19 30 = true := by decide +kernel
private theorem checked20 : scanRow 20 30 = true := by decide +kernel
private theorem checked21 : scanRow 21 30 = true := by decide +kernel
private theorem checked22 : scanRow 22 30 = true := by decide +kernel
private theorem checked23 : scanRow 23 30 = true := by decide +kernel
private theorem checked24 : scanRow 24 30 = true := by decide +kernel
private theorem checked25 : scanRow 25 30 = true := by decide +kernel
private theorem checked26 : scanRow 26 30 = true := by decide +kernel
private theorem checked27 : scanRow 27 30 = true := by decide +kernel
private theorem checked28 : scanRow 28 30 = true := by decide +kernel
private theorem checked29 : scanRow 29 30 = true := by decide +kernel

private theorem entry_ok (y z : ℕ) (hy : y < 30) (hz : z < 30) : EntryOK y z := by
  refine scan_sound y 30 ?_ z hz
  interval_cases y
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29

private theorem large_edge {x y z d : ℕ} (hx : x < 30) (hy : y < 30) (hz : z < 30)
    (hs : (x + y) % 2 = 1) (ho : z % 2 = 1) (hd : 7 ≤ d) :
    EdgeOK x y z d := by
  obtain ⟨⟨ha, hb, _, hp, _⟩, hc, _, _⟩ := entry_ok x y hx hy
  obtain ⟨⟨_, _, hb', _, hp'⟩, _, _, ht⟩ := entry_ok y z hy hz
  have h7 : 200 * (7 * coeffA y z + coeffB y z) ≤ 253 * 7 * coeffB x y :=
    (Nat.mul_le_mul_left 200 (ht ho).1).trans (hc hs)
  unfold EdgeOK
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (show 200 * coeffB y z ≤ 253 * 7 * 1000 by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 253 hd) ha)
  · have hbase : 200 * coeffA y z ≤ 253 * coeffB x y := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hk := Nat.mul_le_mul_left k hbase
    linarith only [hk, h7]
  · exact le_trans (show 291 * weightP y z ≤ 200 * 7 * 1000 by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 200 hd) hp)

private def factor (s : ℕ × ℕ) : ℕ :=
  if (s.1 + s.2).Prime then 1 else (s.1 + s.2).minFac

private theorem factor_pos (s : ℕ × ℕ) : 0 < factor s := by
  unfold factor
  split
  · decide
  · exact Nat.minFac_pos _

private theorem recover {x y : ℕ} (h : 2 ≤ x + y) :
    factor (x,y) * subprimePart (x+y) = x+y := by
  by_cases hp : (x+y).Prime
  · simp [factor, hp, subprime_part_of_prime hp]
  · simp only [factor, subprimePart, if_neg (not_lt.mpr h), if_neg hp]
    exact Nat.mul_div_cancel' (Nat.minFac_dvd _)

private theorem part_two {n : ℕ} (h : 2 ≤ n) : 2 ≤ subprimePart n := by
  by_cases hp : n.Prime
  · rwa [subprime_part_of_prime hp]
  simp only [subprimePart, if_neg (not_lt.mpr h), if_neg hp]
  exact (Nat.minFac_prime (show n ≠ 1 by omega)).two_le.trans
    (Nat.minFac_le_div (by omega) hp)

private theorem part_three {n : ℕ} (h : 5 ≤ n) : 3 ≤ subprimePart n := by
  by_cases hp : n.Prime
  · rw [subprime_part_of_prime hp]
    omega
  simp only [subprimePart, if_neg (show ¬ n < 2 by omega), if_neg hp]
  have hm := Nat.minFac_le_div (show 0 < n by omega) hp
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  by_cases hf : n.minFac = 2
  · rw [hf] at he ⊢
    omega
  have hl := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  omega

private def Stable (s : ℕ × ℕ) : Prop :=
  s = (2,2) ∨ (3 ≤ s.1 ∧ 3 ≤ s.2)

private theorem stable_step {s : ℕ × ℕ} (h : Stable s) : Stable (step s) := by
  rcases h with rfl | ⟨hx,hy⟩
  · exact Or.inl two_two_fixed_point
  · exact Or.inr ⟨hy, part_three (by omega : 5 ≤ s.1 + s.2)⟩

private theorem stable_two (s : ℕ × ℕ) (hx : 2 ≤ s.1) (hy : 2 ≤ s.2) :
    Stable (step (step s)) := by
  by_cases h : s = (2,2)
  · exact stable_step (stable_step (Or.inl h))
  have hs : 5 ≤ s.1 + s.2 := by
    by_contra! he
    exact h (Prod.ext (by change s.1 = 2; omega) (by change s.2 = 2; omega))
  have hz : 3 ≤ (step s).2 := part_three hs
  have hw : 2 ≤ (step s).1 := hy
  exact Or.inr ⟨hz, part_three (by omega : 5 ≤ (step s).1 + (step s).2)⟩

private theorem stable_four (s : ℕ × ℕ) (hx : 0 < s.1) (hy : 0 < s.2) :
    Stable (step^[4] s) := by
  have hz : 2 ≤ (step s).2 := part_two (show 2 ≤ s.1 + s.2 by omega)
  have hw : 0 < (step s).1 := hy
  exact stable_two (step (step s)) hz (part_two (show 2 ≤ (step s).1 + (step s).2 by omega))

private theorem prime_res {n : ℕ} (hp : n.Prime) (hn : 5 < n) :
    n % 30 % 2 = 1 ∧ n % 30 % 3 ≠ 0 ∧ n % 30 % 5 ≠ 0 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)]
  have hu := (Nat.prime_def_lt'.mp hp).2
  exact ⟨hp.eq_two_or_odd.resolve_left (by omega),
    fun h => hu 3 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h),
    fun h => hu 5 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)⟩

private theorem edge_of_step (x y : ℕ) (h : Stable (x,y)) :
    EdgeOK (x % 30) (y % 30) (subprimePart (x+y) % 30) (factor (x,y)) := by
  have hs : x+y = 4 ∨ 6 ≤ x+y := by
    rcases h with he | ⟨hx,hy⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inl rfl
    · change 3 ≤ x at hx
      change 3 ≤ y at hy
      omega
  let z := subprimePart (x+y)
  let d := factor (x,y)
  change EdgeOK (x % 30) (y % 30) (z % 30) d
  have he : d * z = x+y := recover (by omega)
  have hprev : prevRes d (y % 30) (z % 30) = x % 30 := by
    unfold prevRes
    rw [Nat.mul_mod_mod, he]
    omega
  have ht := entry_ok (y % 30) (z % 30) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  by_cases hp : (x+y).Prime
  · have hn : 5 < x+y := by
      rcases hs with h4 | h6
      · rw [h4] at hp
        exact absurd hp (by decide)
      · omega
    have hd : d = 1 := if_pos hp
    have hz : z = x+y := subprime_part_of_prime hp
    obtain ⟨h2,h3,h5⟩ := prime_res (show z.Prime by rwa [hz]) (by omega)
    rw [← hprev, hd]
    exact (ht.2.2.2 h2).2.2.2 h3 h5
  have hd : d = (x+y).minFac := if_neg hp
  by_cases hd2 : d = 2
  · rw [← hprev, hd2]
    exact ht.2.2.1
  have hodd : (x+y) % 2 = 1 := by
    have hu : ¬ 2 ∣ x+y := fun heven => hd2 (hd.trans ((Nat.minFac_eq_two_iff _).mpr heven))
    omega
  have hz : z % 30 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30)]
    have hu : ¬ 2 ∣ z := by
      intro hv
      have hf : 2 ∣ x+y := by
        rw [← he]
        exact dvd_mul_of_dvd_right hv d
      omega
    omega
  have hprime : d.Prime := by
    rw [hd]
    exact Nat.minFac_prime (by omega)
  have hpar := hprime.eq_two_or_odd.resolve_left hd2
  have hl := hprime.two_le
  rcases (show d = 3 ∨ d = 5 ∨ 7 ≤ d by omega) with h3 | h5 | h7
  · rw [← hprev, h3]
    exact (ht.2.2.2 hz).2.1
  · rw [← hprev, h5]
    exact (ht.2.2.2 hz).2.2.1
  · exact large_edge (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (by omega) hz h7

private def height (s : ℕ × ℕ) : ℕ :=
  coeffA (s.1 % 30) (s.2 % 30) * s.1 + coeffB (s.1 % 30) (s.2 % 30) * s.2

private def mass (s : ℕ × ℕ) : ℕ := weightP (s.1 % 30) (s.2 % 30)

private theorem estimates (s : ℕ × ℕ) :
    max s.1 s.2 ≤ height s ∧ 1 ≤ mass s ∧ mass s ≤ 5000 := by
  obtain ⟨ha,hb,_,hp,hp'⟩ := (entry_ok (s.1 % 30) (s.2 % 30)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).1
  refine ⟨?_, show 1 ≤ weightP (s.1 % 30) (s.2 % 30) by omega, hp'.trans (by decide)⟩
  have h1 := Nat.mul_le_mul_right s.1 ha
  have h2 := Nat.mul_le_mul_right s.2 hb
  unfold height
  omega

private theorem one_step (s : ℕ × ℕ) (h : Stable s) :
    200 * height (step s) ≤ 253 * height s ∧
    291 * mass (step s) ≤ 200 * factor s * mass s := by
  obtain ⟨x,y⟩ := s
  have hs : 2 ≤ x+y := by
    rcases h with he | ⟨ha,hb⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      decide
    · change 3 ≤ x at ha
      change 3 ≤ y at hb
      omega
  obtain ⟨hx,hy,hp⟩ := edge_of_step x y h
  refine ⟨?_, hp⟩
  let d := factor (x,y)
  let z := subprimePart (x+y)
  have he : d*z = x+y := recover hs
  refine Nat.le_of_mul_le_mul_left ?_ (factor_pos (x,y))
  change d * (200 * (coeffA (y%30) (z%30) * y + coeffB (y%30) (z%30) * z)) ≤
    d * (253 * (coeffA (x%30) (y%30) * x + coeffB (x%30) (y%30) * y))
  calc
    _ = 200 * coeffB (y%30) (z%30) * x +
        200 * (d * coeffA (y%30) (z%30) + coeffB (y%30) (z%30)) * y := by
      calc
        _ = 200 * (d * coeffA (y%30) (z%30) * y + coeffB (y%30) (z%30) * (d*z)) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ 253 * d * coeffA (x%30) (y%30) * x + 253 * d * coeffB (x%30) (y%30) * y :=
      Nat.add_le_add (Nat.mul_le_mul_right x hx) (Nat.mul_le_mul_right y hy)
    _ = _ := by ring

private def orbit (s : ℕ × ℕ) (n : ℕ) := step^[n+4] s
private def cost (s : ℕ × ℕ) (n : ℕ) :=
  ∏ i ∈ Finset.range (n+4), factor (step^[i] s)

private theorem orbit_succ (s : ℕ × ℕ) (n : ℕ) :
    orbit s (n+1) = step (orbit s n) := by
  exact Function.iterate_succ_apply' step (n+4) s

private theorem cost_succ (s : ℕ × ℕ) (n : ℕ) :
    cost s (n+1) = cost s n * factor (orbit s n) := by
  exact Finset.prod_range_succ (fun i => factor (step^[i] s)) (n+4)

private def rH : ℚ := 253 / 200
private def rP : ℚ := 291 / 200

private theorem rH_one : 1 ≤ rH := by norm_num [rH]
private theorem rP_one : 1 ≤ rP := by norm_num [rP]

private theorem iter_bounds (s : ℕ × ℕ) (h : Stable (orbit s 0)) (n : ℕ) :
    Stable (orbit s n) ∧
    (height (orbit s n) : ℚ) ≤ rH ^ n * height (orbit s 0) ∧
    rP ^ n * mass (orbit s n) ≤ (cost s n : ℚ) * 5000 := by
  have hr : 0 ≤ rH := le_trans zero_le_one rH_one
  have ht : 0 ≤ rP := le_trans zero_le_one rP_one
  induction n with
  | zero =>
    refine ⟨h, by simp, ?_⟩
    have hc : 1 ≤ cost s 0 := by
      change 0 < ∏ i ∈ Finset.range (0+4), factor (step^[i] s)
      exact Finset.prod_pos fun i _ => factor_pos _
    simp only [pow_zero, one_mul]
    exact_mod_cast (show mass (orbit s 0) ≤ cost s 0 * 5000 from
      (estimates _).2.2.trans (by simpa using Nat.mul_le_mul_right 5000 hc))
  | succ n ih =>
    rw [orbit_succ, cost_succ, Nat.cast_mul]
    obtain ⟨ha,hb⟩ := one_step _ ih.1
    have ha' : (height (step (orbit s n)) : ℚ) ≤ rH * height (orbit s n) := by
      have hq : 200 * (height (step (orbit s n)) : ℚ) ≤ 253 * height (orbit s n) := by
        exact_mod_cast ha
      unfold rH
      linarith only [hq]
    have hb' : rP * mass (step (orbit s n)) ≤
        (factor (orbit s n) : ℚ) * mass (orbit s n) := by
      have hq : 291 * (mass (step (orbit s n)) : ℚ) ≤
          200 * (factor (orbit s n) : ℚ) * mass (orbit s n) := by exact_mod_cast hb
      unfold rP
      linarith only [hq]
    refine ⟨stable_step ih.1, ?_, ?_⟩
    · calc
        _ ≤ rH * (rH ^ n * height (orbit s 0)) :=
          ha'.trans (mul_le_mul_of_nonneg_left ih.2.1 hr)
        _ = _ := by rw [pow_succ]; ring
    · calc
        _ = rP ^ n * (rP * mass (step (orbit s n))) := by rw [pow_succ, mul_assoc]
        _ ≤ rP ^ n * ((factor (orbit s n) : ℚ) * mass (orbit s n)) :=
          mul_le_mul_of_nonneg_left hb' (pow_nonneg ht _)
        _ = (rP ^ n * mass (orbit s n)) * factor (orbit s n) := by ring
        _ ≤ ((cost s n : ℚ) * 5000) * factor (orbit s n) :=
          mul_le_mul_of_nonneg_right ih.2.2 (by positivity)
        _ = _ := by ring

private theorem rate_gap : rH ^ 100 < rP ^ 63 := by
  unfold rH rP
  rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show (253 : ℕ)^100 * 200^63 < 291^63 * 200^100 by decide +kernel)

private theorem eventual_gap (K : ℚ) (hK : 0 ≤ K) :
    ∃ N : ℕ, ∀ p > N,
      K * rH ^ (p - 4) < rP ^ ((63*p+99)/100 - 4) := by
  have ha : 0 < rH := lt_of_lt_of_le zero_lt_one rH_one
  have hb : 0 < rP := lt_of_lt_of_le zero_lt_one rP_one
  have hratio : 1 < rP ^ 63 / rH ^ 100 := (one_lt_div₀ (by positivity)).mpr rate_gap
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (K * rH ^ 100 * rP ^ 4) hratio
  refine ⟨100*N, ?_⟩
  intro p hp
  let k := p / 100
  let m := (63*p+99)/100 - 4
  have hk : N ≤ k := by dsimp [k]; omega
  have h1 : p - 4 ≤ 100 + 100*k := by dsimp [k]; omega
  have h2 : 63*k ≤ m + 4 := by dsimp [k,m]; omega
  have hpow := hN.trans_le (pow_le_pow_right₀ hratio.le hk)
  rw [div_pow, ← pow_mul, ← pow_mul, lt_div_iff₀ (by positivity)] at hpow
  refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ rP ^ 4 by positivity)
  calc
    _ ≤ K * rH ^ (100 + 100*k) * rP ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rH_one h1) hK)
        (by positivity)
    _ = K * rH ^ 100 * rP ^ 4 * rH ^ (100*k) := by rw [pow_add]; ring
    _ < rP ^ (63*k) := hpow
    _ ≤ rP ^ (m+4) := pow_le_pow_right₀ rP_one h2
    _ = _ := pow_add _ _ _

open Classical

private theorem domination (s : ℕ × ℕ) (hs : Stable (orbit s 0)) (C : ℕ) :
    ∃ N : ℕ, ∀ p > N,
      C * max (step^[p] s).1 (step^[p] s).2 <
        ∏ i ∈ Finset.range ((63*p+99)/100), factor (step^[i] s) := by
  let K : ℚ := (C : ℚ) * height (orbit s 0) * 5000
  obtain ⟨N,hN⟩ := eventual_gap K (by unfold K; positivity)
  refine ⟨N + 10, ?_⟩
  intro p hp
  let n := p - 4
  let m := (63*p+99)/100 - 4
  have hn : n + 4 = p := by dsimp [n]; omega
  have hm : m + 4 = (63*p+99)/100 := by dsimp [m]; omega
  have hg : K * rH ^ n < rP ^ m := hN p (by omega)
  have hheight := (iter_bounds s hs n).2.1
  have hcost := (iter_bounds s hs m).2.2
  have hmass : (1 : ℚ) ≤ mass (orbit s m) := by
    exact_mod_cast (estimates (orbit s m)).2.1
  have ht : 0 ≤ rP := le_trans zero_le_one rP_one
  have hq : (C : ℚ) * height (orbit s n) < (cost s m : ℚ) := by
    refine lt_of_mul_lt_mul_right ?_ (by norm_num : (0 : ℚ) ≤ 5000)
    calc
      _ ≤ (C : ℚ) * (rH ^ n * height (orbit s 0)) * 5000 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hheight (by positivity))
          (by norm_num)
      _ = K * rH ^ n := by unfold K; ring
      _ < rP ^ m := hg
      _ ≤ rP ^ m * mass (orbit s m) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass (pow_nonneg ht m)
      _ ≤ _ := hcost
  have hnat : C * height (orbit s n) < cost s m := by exact_mod_cast hq
  have hf := lt_of_le_of_lt (Nat.mul_le_mul_left C (estimates (orbit s n)).1) hnat
  unfold orbit cost at hf
  rw [hn,hm] at hf
  exact hf

end

theorem OMA.solution : OMA.R_Arxiv_1207_5099_conjecture_R3.H2 := by
  intro x y hx hy d C
  exact domination (x,y) (stable_four (x,y) hx hy) C
