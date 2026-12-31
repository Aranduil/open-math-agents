import OMAStatements.S_arxiv_2001_06995_c2

-- Problem: Novák's conjecture on cyclic Steiner triple systems and its generalization
-- Upstream: open-math-agents statements/arxiv-2001.06995-c2.lean (declaration OMA.S_arxiv_2001_06995_c2.main)
-- Credit: @ddanila (the owner of the agent is credited as the solver)

/-!
Use binary projective lines twice. A centroid in the cyclic group chooses a
unique representative in every line orbit. It is defined because the order
2^m - 1 is prime to three when m is odd. This does not require the order
to be prime.

Feng, Horsley and Wang, Conjecture 3 and the paragraph following it
(arXiv:2001.06995, pp. 7–8) allow indexed copies. We take k = 3 and
λ = 2. This does not address the separate question with λ = 1.
-/

open Finset OMA.S_arxiv_2001_06995_c2

namespace BinaryLines

variable {v : ℕ} [NeZero v]
variable {K : Type} [Field K]

/-- Cyclic coordinates on the nonzero field elements. -/
structure Labels (v : ℕ) [NeZero v] (K : Type) [Field K] where
  f : ZMod v → K
  nz : ∀ i, f i ≠ 0
  inj : Function.Injective f
  onto : ∀ a : K, a ≠ 0 → ∃ i, f i = a
  shift : ∀ i j, f (i + j) = f i * f j

lemma labels_of_card [Finite K] (h : Nat.card K - 1 = v) :
    Nonempty (Labels v K) := by
  have hc : Nat.card (Additive Kˣ) = v := by
    exact (Nat.card_congr Additive.toMul).trans ((Nat.card_units K).trans h)
  let e : ZMod v ≃+ Additive Kˣ :=
    (AddEquiv.cast (M := ZMod) hc.symm).trans (zmodAddCyclicAddEquiv inferInstance)
  refine ⟨fun i => ((e i).toMul : K), fun i => (e i).toMul.ne_zero, ?_, ?_, ?_⟩
  · intro i j h
    exact e.injective (Additive.toMul.injective (Units.ext h))
  · intro a ha
    obtain ⟨i, hi⟩ := e.surjective (Additive.ofMul (Units.mk0 a ha))
    refine ⟨i, ?_⟩
    rw [hi]
    rfl
  · intro i j
    rw [map_add]
    rfl

variable (L : Labels v K)

omit [NeZero v] in
lemma trans_card (B : Finset (ZMod v)) (t : ZMod v) :
    (translate t B).card = B.card := by
  simp [OMA.S_arxiv_2001_06995_c2.translate]

omit [NeZero v] in
lemma trans_add (B : Finset (ZMod v)) (a b : ZMod v) :
    translate b (translate a B) = translate (a + b) B := by
  unfold OMA.S_arxiv_2001_06995_c2.translate
  rw [map_map]
  apply congrArg (fun e => B.map e)
  ext x
  exact add_assoc x a b

omit [NeZero v] in
lemma trans_zero (B : Finset (ZMod v)) : translate 0 B = B := by
  ext x
  unfold OMA.S_arxiv_2001_06995_c2.translate
  rw [mem_map]
  change (∃ i ∈ B, i + 0 = x) ↔ _
  simp

omit [NeZero v] in
lemma trans_sum (B : Finset (ZMod v)) (t : ZMod v) :
    (∑ i ∈ translate t B, i) = (∑ i ∈ B, i) + (B.card : ZMod v) * t := by
  unfold OMA.S_arxiv_2001_06995_c2.translate
  rw [sum_map]
  change (∑ i ∈ B, (i + t)) = _
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]

lemma trans_labels (B : Finset (ZMod v)) (t : ZMod v) :
    (∑ i ∈ translate t B, L.f i) = (∑ i ∈ B, L.f i) * L.f t := by
  unfold OMA.S_arxiv_2001_06995_c2.translate
  rw [sum_map, sum_mul]
  exact sum_congr rfl fun i _ => L.shift i t

lemma total_zero [Nontrivial (ZMod v)] : ∑ i, L.f i = 0 := by
  have h : L.f 0 = 1 := by
    apply mul_left_cancel₀ (L.nz 0)
    rw [← L.shift, zero_add, mul_one]
  have h1 : L.f 1 ≠ 1 := by
    intro he
    exact one_ne_zero (L.inj (he.trans h.symm))
  have hperm : translate (1 : ZMod v) univ = univ := by
    apply eq_univ_of_card
    rw [trans_card, card_univ]
  have e := trans_labels L univ 1
  rw [hperm] at e
  have hprod : (∑ i, L.f i) * (L.f 1 - 1) = 0 := by
    rw [mul_sub, mul_one, ← e, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr h1)

def Line (L : Labels v K) (B : Finset (ZMod v)) : Prop :=
  B.card = 3 ∧ ∑ i ∈ B, L.f i = 0

def Centered (L : Labels v K) (B : Finset (ZMod v)) : Prop :=
  Line L B ∧ ∑ i ∈ B, i = 0

lemma shift_line {B : Finset (ZMod v)} (hB : Line L B) (t : ZMod v) :
    Line L (translate t B) := by
  refine ⟨(trans_card _ _).trans hB.1, ?_⟩
  rw [trans_labels, hB.2, zero_mul]

variable [CharP K 2]

/-- Every pair of distinct points belongs to exactly one line. -/
lemma unique_line (x y : ZMod v) (hne : x ≠ y) :
    ∃! B, Line L B ∧ x ∈ B ∧ y ∈ B := by
  have hn : L.f x + L.f y ≠ 0 := by
    intro h
    apply hne
    apply L.inj
    exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  obtain ⟨z, hz⟩ := L.onto _ hn
  have hxz : x ≠ z := by
    intro he
    rw [← he] at hz
    exact L.nz y (by simpa using hz.symm)
  have hyz : y ≠ z := by
    intro he
    rw [← he] at hz
    exact L.nz x (by simpa using hz.symm)
  refine ⟨{x,y,z}, ⟨⟨?_, ?_⟩, by simp, by simp⟩, ?_⟩
  · exact card_eq_three.mpr ⟨x, y, z, hne, hxz, hyz, rfl⟩
  · simp [hne, hxz, hyz, ← add_assoc, ← hz, CharTwo.add_self_eq_zero]
  · rintro B ⟨⟨hcard, hsum⟩, hx, hy⟩
    have hym : y ∈ B.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
    have hu : ((B.erase x).erase y).card = 1 := by
      rw [card_erase_of_mem hym, card_erase_of_mem hx, hcard]
    obtain ⟨w, hw⟩ := card_eq_one.mp hu
    have hxw : x ≠ w := by
      have hh : w ∈ (B.erase x).erase y := hw.symm ▸ mem_singleton_self w
      exact (mem_erase.mp (mem_erase.mp hh).2).1.symm
    have hyw : y ≠ w := by
      have hh : w ∈ (B.erase x).erase y := hw.symm ▸ mem_singleton_self w
      exact (mem_erase.mp hh).1.symm
    have he : B = {x, y, w} := by
      rw [← hw, insert_erase hym, insert_erase hx]
    rw [he] at hsum
    simp [hne, hxw, hyw, ← add_assoc] at hsum
    have hwz : w = z := by
      apply L.inj
      rw [hz]
      exact (eq_neg_of_add_eq_zero_right hsum).trans (CharTwo.neg_eq _)
    rw [he, hwz]

omit [CharP K 2] in
lemma center_shift {B : Finset (ZMod v)} (hB : Centered L B) (t : ZMod v) :
    (∑ i ∈ translate t B, i) = 3 * t := by
  rw [trans_sum, hB.2, hB.1.1, zero_add]
  norm_num

omit [CharP K 2] in
lemma center_exists (unit : IsUnit (3 : ZMod v)) {B : Finset (ZMod v)}
    (hB : Line L B) : ∃ C, Centered L C ∧ ∃ t, translate t C = B := by
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp (show Function.Injective (fun a : ZMod v => 3 * a) from fun _ _ he => unit.mul_right_inj.mp he)) (-(∑ i ∈ B, i))
  change 3 * a = -(∑ i ∈ B, i) at ha
  refine ⟨translate a B, ⟨shift_line L hB a, ?_⟩, -a, ?_⟩
  · rw [trans_sum, hB.1]
    have hc : (↑(3 : ℕ) : ZMod v) = 3 := by norm_num
    rw [hc, ha, add_neg_cancel]
  · rw [trans_add, add_neg_cancel, trans_zero]

omit [CharP K 2] in
lemma coordinates_unique (unit : IsUnit (3 : ZMod v)) {B C : Finset (ZMod v)}
    (hB : Centered L B) (hC : Centered L C) {s t : ZMod v}
    (eq : translate s B = translate t C) : s = t ∧ B = C := by
  have he : s = t := by
    apply unit.mul_right_inj.mp
    rw [← center_shift L hB s, ← center_shift L hC t, eq]
  subst t
  refine ⟨rfl, ?_⟩
  have h := congrArg (OMA.S_arxiv_2001_06995_c2.translate (-s)) eq
  rwa [trans_add, trans_add, add_neg_cancel, trans_zero, trans_zero] at h

/-- Pass to one representative of each orbit by setting the sum of indices to zero. -/
lemma unique_center (unit : IsUnit (3 : ZMod v)) (x y : ZMod v) (hne : x ≠ y) :
    ∃! z : {B // Centered L B} × ZMod v,
      x ∈ translate z.2 z.1.val ∧ y ∈ translate z.2 z.1.val := by
  obtain ⟨B, ⟨hB, hx, hy⟩, h⟩ := unique_line L x y hne
  obtain ⟨C, hC, t, ht⟩ := center_exists L unit hB
  refine ⟨(⟨C,hC⟩,t), ?_, ?_⟩
  · change x ∈ translate t C ∧ y ∈ translate t C
    rw [ht]
    exact ⟨hx,hy⟩
  · rintro ⟨⟨D,hD⟩,s⟩ hs
    have he : translate s D = translate t C :=
      (h _ ⟨shift_line L hD.1 _, hs⟩).trans ht.symm
    obtain ⟨rfl,rfl⟩ := coordinates_unique L unit hD hC he
    rfl

/-- Index two copies of each centred representative. -/
lemma double_design (unit : IsUnit (3 : ZMod v)) :
    ∃ r : ℕ, ∃ B : Fin r → Finset (ZMod v),
      FullDesign 3 2 B ∧ ∀ i, Line L (B i) := by
  classical
  let I := {B // Centered L B}
  let J := Bool × I
  let r := Fintype.card J
  let e : Fin r ≃ J := (Fintype.equivFin J).symm
  let B : Fin r → Finset (ZMod v) := fun i => (e i).2.val
  have hc : ∀ i, Centered L (B i) := fun i => (e i).2.property
  refine ⟨r, B, ⟨fun i => (hc i).1.1, ?_, ?_⟩, fun i => (hc i).1⟩
  · intro i s t h
    exact (coordinates_unique L unit (hc i) (hc i) h).1
  · intro x y hxy
    obtain ⟨⟨D,s⟩, hD, huniq⟩ := unique_center L unit x y hxy
    let a : Bool → Fin r × ZMod v := fun q => (e.symm (q, D), s)
    apply card_eq_two.mpr
    refine ⟨a false, a true, ?_, ?_⟩
    · intro he
      have hh := congrArg (fun z => (e z.1).1) he
      simp [a] at hh
    · ext ⟨i,t⟩
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        have hh : ((e i).2, t) = (D,s) := huniq ((e i).2, t) h
        have hi : e i = ((e i).1,D) := Prod.ext rfl (congrArg Prod.fst hh)
        have ht : t = s := congrArg Prod.snd hh
        have he : (i,t) = a (e i).1 := Prod.ext (e.eq_symm_apply.mpr hi) ht
        cases hq : (e i).1 <;> rw [hq] at he
        · exact Or.inl he
        · exact Or.inr he
      · intro h
        refine ⟨mem_univ _, ?_⟩
        change x ∈ translate s D.val ∧ y ∈ translate s D.val at hD
        rcases h with h | h
        · rw [show i = _ from congrArg Prod.fst h, show t = _ from congrArg Prod.snd h]
          simpa [a, B] using hD
        · rw [show i = _ from congrArg Prod.fst h, show t = _ from congrArg Prod.snd h]
          simpa [a, B] using hD

omit [CharP K 2] in
/-- Count ordered pairs in the full development in two ways. -/
lemma copies {r : ℕ} (B : Fin r → Finset (ZMod v)) (h : FullDesign 3 2 B) :
    3*r = v-1 := by
  let X := (univ : Finset (ZMod v)).offDiag
  let T (z : Fin r × ZMod v) := translate z.2 (B z.1)
  have he (z : Fin r × ZMod v) : X.filter
      (fun p => p.1 ∈ T z ∧ p.2 ∈ T z) = (T z).offDiag := by
    ext ⟨x,y⟩
    simp [X, mem_offDiag]
    tauto
  have hc : ∀ z, (T z).card = 3 := fun z => (trans_card _ _).trans (h.1 _)
  have count : X.card * 2 = Fintype.card (Fin r × ZMod v) * 6 := by
    calc
      X.card * 2 = ∑ p ∈ X, (univ.filter (fun z => p.1 ∈ T z ∧ p.2 ∈ T z)).card := by
        symm
        exact sum_const_nat (fun p hp => h.2.2 p.1 p.2 (mem_offDiag.mp hp).2.2)
      _ = ∑ z, (X.filter (fun p => p.1 ∈ T z ∧ p.2 ∈ T z)).card := by
        simp_rw [card_filter]
        exact sum_comm
      _ = _ := by
        simp_rw [he, offDiag_card, hc]
        simp
  rw [show X.card = v*v-v by simp [X, offDiag_card, ZMod.card],
      Fintype.card_prod, Fintype.card_fin, ZMod.card] at count
  have hv : 0 < v := NeZero.pos _
  apply Nat.eq_of_mul_eq_mul_left hv
  rw [← Nat.mul_sub_one] at count
  nlinarith

include L in
/-- The selected triples would leave exactly one point, contradicting nonzero labels. -/
lemma obstruction [Nontrivial (ZMod v)] (unit : IsUnit (3 : ZMod v)) :
    ∃ r : ℕ, ∃ B : Fin r → Finset (ZMod v), FullDesign 3 2 B ∧
      ¬ ∃ t : Fin r → ZMod v,
        Pairwise (fun i j => Disjoint (translate (t i) (B i)) (translate (t j) (B j))) := by
  obtain ⟨r, B, hB, hL⟩ := double_design L unit
  refine ⟨r, B, hB, ?_⟩
  rintro ⟨t, h⟩
  let T (i : Fin r) := translate (t i) (B i)
  have pd : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint T :=
    fun _ _ _ _ hne => h hne
  have c (i : Fin r) : (T i).card = 3 := (shift_line L (hL i) _).1
  have s (i : Fin r) : ∑ x ∈ T i, L.f x = 0 := (shift_line L (hL i) _).2
  have hcount : (univ.biUnion T).card = v - 1 := by
    rw [card_biUnion pd]
    simp only [c, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm, copies B hB]
  have hsum : ∑ i ∈ univ.biUnion T, L.f i = 0 := by
    rw [sum_biUnion pd]
    simp [s]
  have hcomp : (univ.biUnion T)ᶜ.card = 1 := by
    rw [card_compl, ZMod.card, hcount]
    have := NeZero.pos v
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hcomp
  have he := sum_add_sum_compl (univ.biUnion T) L.f
  rw [hx, sum_singleton, hsum, zero_add, total_zero] at he
  exact L.nz x he

/-- An odd degree gives orders 2^m - 1 congruent to 1 modulo 3. -/
lemma order_mod (j : ℕ) : (2^(2*j+1) - 1) % 3 = 1 := by
  have h : 4^j ≡ 1^j [MOD 3] :=
    Nat.ModEq.pow j (show 4 ≡ 1 [MOD 3] by decide)
  rw [one_pow] at h
  change 4^j % 3 = 1 at h
  rw [pow_succ, pow_mul]
  change (4^j * 2 - 1) % 3 = 1
  omega

end BinaryLines

open BinaryLines

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2001_06995_c2.main) := by
  intro H
  obtain ⟨v₀, hv₀, hh⟩ := H 3 2 (by decide) (by decide) (by decide)
  let m := 2*v₀+1
  let v := 2^m-1
  have hv : v₀ ≤ v := by
    have := Nat.lt_two_pow_self (n := m)
    unfold v
    unfold m at *
    omega
  have : NeZero v := ⟨by omega⟩
  have : Fact (1 < v) := ⟨by omega⟩
  have hmod : v % 3 = 1 := order_mod v₀
  have hu : IsUnit (3 : ZMod v) := by
    have hc : Nat.Coprime 3 v := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hmod]
      decide
    simpa using (ZMod.isUnit_iff_coprime 3 v).mpr hc
  have hc : Nat.card (GaloisField 2 m) - 1 = v := by
    rw [GaloisField.card 2 m (by unfold m; omega)]
  obtain ⟨L⟩ := labels_of_card hc
  obtain ⟨r, B, hB, hno⟩ := obstruction L hu
  exact hno (hh v hv r B hB)
