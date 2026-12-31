import OMAStatements.S_oeis_a226265_c2
import Mathlib

/-!
Proof of `oeis-a226265-c2`. An additive code of type (n+1, 3; n, 1, 1, 1) contains every vector (0, y)
with 2 y = 0, and the vectors x with (x, 0) in the code form a hyperplane c · x = 0 (`ofType_exists`).
So the code is the preimage of a group H of order 8 under (x, y) ↦ (c · x, y mod 4), where H is generated
by v and w with 2 v of nonzero Z_4 part, w of order two, and w not equal to 0 or 2 v on the Z_4 part
(`Good`). Conversely every such preimage is a code of this type (`exists_ofType`), and c and H are
determined by the code (`comap_inj`). There are 1344 pairs (v, w), 8 for each H (`card_Good`,
`card_fiber`), so 168 groups H, and 2^(n+1) - 1 vectors c ≠ 0.
-/

namespace OMA.P_oeis_a226265_c2

private abbrev W := ZMod 2 × (Fin 3 → ZMod 4)

private def Good (p : W × W) : Prop :=
  (2 : ℤ) • p.1.2 ≠ 0 ∧ (2 : ℤ) • p.2 = 0 ∧ p.2.2 ≠ 0 ∧ p.2.2 ≠ (2 : ℤ) • p.1.2

private def K (p : W × W) : AddSubgroup W :=
  AddSubgroup.zmultiples p.1 ⊔ AddSubgroup.zmultiples p.2

private lemma mem_K (p : W × W) (x : W) : x ∈ K p ↔ ∃ a b : ℤ, a • p.1 + b • p.2 = x := by
  unfold K
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, AddSubgroup.mem_zmultiples_iff.2 ⟨a, rfl⟩, _,
      AddSubgroup.mem_zmultiples_iff.2 ⟨b, rfl⟩, rfl⟩

private lemma four_smul (x : W) : (4 : ℤ) • x = 0 := by
  ext i
  · have : ∀ y : ZMod 2, (4 : ℤ) • y = 0 := by decide
    exact this _
  · have : ∀ y : ZMod 4, (4 : ℤ) • y = 0 := by decide
    exact this _

private lemma key {p : W × W} (hp : Good p) (a b : ℤ) (h : (a • p.1 + b • p.2).2 = 0) :
    (4 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have h2' : (2 : ℤ) • p.2.2 = 0 := congrArg Prod.snd h2
  have h5 : (4 : ℤ) • p.1.2 = 0 := congrArg Prod.snd (four_smul p.1)
  have h : a • p.1.2 + b • p.2.2 = 0 := h
  have ha : (2 : ℤ) ∣ a := by
    by_contra hc
    obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c + 1 := ⟨a / 2, by omega⟩
    apply h1
    linear_combination (exp := 1) (2 : ℤ) • h - b • h2' - c • h5
  obtain ⟨c, rfl⟩ := ha
  rcases Int.even_or_odd' c with ⟨c, rfl | rfl⟩ <;> rcases Int.even_or_odd' b with ⟨b, rfl | rfl⟩
  · constructor <;> omega
  · exact absurd (by linear_combination (exp := 1) h - b • h2' - c • h5) h3
  · exact absurd (by linear_combination (exp := 1) h - b • h2' - c • h5) h1
  · exact absurd (by linear_combination (exp := 1) h - b • h2' - (c + 1) • h5) h4

private def g (p : W × W) (q : Fin 4 × Fin 2) : W := ((q.1 : ℕ) : ℤ) • p.1 + ((q.2 : ℕ) : ℤ) • p.2

private lemma g_inj {p : W × W} (hp : Good p) : Function.Injective (g p) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : (((a : ℕ) : ℤ) - ((c : ℕ) : ℤ)) • p.1 + (((b : ℕ) : ℤ) - ((d : ℕ) : ℤ)) • p.2 = 0 := by
    have h : ((a : ℕ) : ℤ) • p.1 + ((b : ℕ) : ℤ) • p.2
      = ((c : ℕ) : ℤ) • p.1 + ((d : ℕ) : ℤ) • p.2 := h
    linear_combination (exp := 1) h
  obtain ⟨h1, h2⟩ := key hp _ _ (congrArg Prod.snd h')
  have := a.2; have := b.2; have := c.2; have := d.2
  ext <;> simp <;> omega

private lemma mem_K_g {p : W × W} (hp : Good p) (x : W) : x ∈ K p ↔ ∃ q, g p q = x := by
  rw [mem_K]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨(⟨(a % 4).toNat, by omega⟩, ⟨(b % 2).toNat, by omega⟩), ?_⟩
    have e1 : (((a % 4).toNat : ℕ) : ℤ) = a - 4 * (a / 4) := by omega
    have e2 : (((b % 2).toNat : ℕ) : ℤ) = b - 2 * (b / 2) := by omega
    simp only [g, e1, e2]
    linear_combination (exp := 1) -(a / 4) • four_smul p.1 - (b / 2) • hp.2.1
  · rintro ⟨q, rfl⟩
    exact ⟨_, _, rfl⟩

private lemma card_K {p : W × W} (hp : Good p) : Nat.card (K p) = 8 := by
  have : ((K p : AddSubgroup W) : Set W) = Set.range (g p) := by
    ext x; simp only [SetLike.mem_coe, mem_K_g hp, Set.mem_range]
  have h2 : Nat.card (K p) = Nat.card (Set.range (g p)) := by
    rw [← this]; rfl
  rw [h2, Nat.card_range_of_injective (g_inj hp)]
  simp

open Classical in
private lemma card_Good : (Finset.univ.filter Good).card = 1344 := by
  have h1 : (Finset.univ.filter Good) =
      (Finset.univ.filter fun v : W => (2 : ℤ) • v.2 ≠ 0).biUnion fun v =>
        ((Finset.univ.filter fun w : W => (2 : ℤ) • w = 0) \
          {(0, 0), (1, 0), (0, (2 : ℤ) • v.2), (1, (2 : ℤ) • v.2)}).image fun w => (v, w) := by
    ext ⟨v, w⟩
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have h01 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨v, h1, w, ⟨h2, ?_⟩, rfl, rfl⟩
      rintro (h | h | h | h) <;> simp [h] at h3 h4
    · rintro ⟨v', h1, w', ⟨h2, h3⟩, rfl, rfl⟩
      push Not at h3
      refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
      · rcases h01 w'.1 with h0 | h0
        · exact h3.1 (Prod.ext h0 h)
        · exact h3.2.1 (Prod.ext h0 h)
      · rcases h01 w'.1 with h0 | h0
        · exact h3.2.2.left (Prod.ext h0 h)
        · exact h3.2.2.right (Prod.ext h0 h)
  rw [h1, Finset.card_biUnion]
  · have hc : ∀ v ∈ (Finset.univ.filter fun v : W => (2 : ℤ) • v.2 ≠ 0),
        (((Finset.univ.filter fun w : W => (2 : ℤ) • w = 0) \
          {(0, 0), (1, 0), (0, (2 : ℤ) • v.2), (1, (2 : ℤ) • v.2)}).image fun w => (v, w)).card
          = 12 := by
      intro v hv
      have hv : (2 : ℤ) • v.2 ≠ 0 := by simpa using hv
      rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
        Finset.card_sdiff_of_subset]
      · have h16 : (Finset.univ.filter fun w : W => (2 : ℤ) • w = 0).card = 16 := by
          have : (Finset.univ.filter fun w : ZMod 2 × (Fin 3 → ZMod 4) =>
            (2 : ℤ) • w.1 = 0 ∧ ∀ i, (2 : ℤ) • w.2 i = 0).card = 16 := by decide +kernel
          rw [← this]
          refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
          simp [Prod.ext_iff, funext_iff]
        rw [h16, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp
        · have h0 : ¬ (0 : Fin 3 → ZMod 4) = (2 : ℤ) • v.2 := Ne.symm hv
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h0]; simp
        · have h0 : ¬ (0 : Fin 3 → ZMod 4) = (2 : ℤ) • v.2 := Ne.symm hv
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h0]; simp
      · have h4 : (2 : ℤ) • (2 : ℤ) • v.2 = 0 := by
          rw [smul_smul]; exact congrArg Prod.snd (four_smul v)
        have h20 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
        have h00 : (2 : ℤ) • (0 : ZMod 2) = 0 := by decide
        have h01 : (2 : ℤ) • (0 : Fin 3 → ZMod 4) = 0 := smul_zero _
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw with rfl | rfl | rfl | rfl
        · exact Prod.ext h00 h01
        · exact Prod.ext h20 h01
        · exact Prod.ext h00 h4
        · exact Prod.ext h20 h4
    rw [Finset.sum_congr rfl hc, Finset.sum_const]
    have h112 : (Finset.univ.filter fun v : W => (2 : ℤ) • v.2 ≠ 0).card = 112 := by
      have : (Finset.univ.filter fun w : ZMod 2 × (Fin 3 → ZMod 4) =>
          ¬ ∀ i, (2 : ℤ) • w.2 i = 0).card = 112 := by decide +kernel
      rw [← this]
      refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
      simp [funext_iff]
    rw [h112]; rfl
  · intro x _ y _ hxy
    refine Finset.disjoint_left.2 ?_
    intro z hz hz'
    simp only [Finset.mem_image] at hz hz'
    obtain ⟨_, _, rfl⟩ := hz
    obtain ⟨_, _, h⟩ := hz'
    exact hxy (Prod.mk.inj h).1.symm

open Classical in
private lemma card_fiber {p : W × W} (hp : Good p) :
    ((Finset.univ.filter Good).filter fun q => K q = K p).card = 8 := by
  have hF : (Finset.univ.filter fun x : (Fin 4 × Fin 2) × (Fin 4 × Fin 2) =>
      (x.1.1 : ℕ) % 2 = 1 ∧ (x.2.1 : ℕ) % 2 = 0 ∧ (x.2.2 : ℕ) = 1).card = 8 := by decide +kernel
  rw [← hF, ← Finset.card_image_of_injective _ ((g_inj hp).prodMap (g_inj hp))]
  refine congrArg Finset.card (Finset.ext ?_)
  rintro ⟨v, w⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists,
    Prod.map_apply, Prod.mk.injEq]
  have h4 := four_smul p.1
  have h2 := hp.2.1
  constructor
  · rintro ⟨hq, hK⟩
    have hv : v ∈ K p := by rw [← hK]; exact (mem_K _ _).2 ⟨1, 0, by simp⟩
    have hw : w ∈ K p := by rw [← hK]; exact (mem_K _ _).2 ⟨0, 1, by simp⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := (mem_K_g hp _).1 hv
    obtain ⟨⟨c, d⟩, rfl⟩ := (mem_K_g hp _).1 hw
    refine ⟨a, b, c, d, ⟨?_, ?_, ?_⟩, rfl, rfl⟩
    · by_contra hc
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (a : ℕ) = 2 * m := ⟨(a : ℕ) / 2, by omega⟩
      apply hq.1
      have : (2 : ℤ) • g p (a, b) = 0 := by
        simp only [g, hm]; push_cast
        linear_combination (exp := 1) (m : ℤ) • h4 + ((b : ℕ) : ℤ) • h2
      exact congrArg Prod.snd this
    · have h : (2 : ℤ) • g p (c, d) = 0 := hq.2.1
      have h' : (2 * ((c : ℕ) : ℤ)) • p.1 + (2 * ((d : ℕ) : ℤ)) • p.2 = 0 := by
        rw [← h]; simp only [g]; module
      have := (key hp _ _ (congrArg Prod.snd h')).1
      omega
    · by_contra hd
      have hd0 : (d : ℕ) = 0 := by have := d.2; omega
      have h : (2 : ℤ) • g p (c, d) = 0 := hq.2.1
      have h' : (2 * ((c : ℕ) : ℤ)) • p.1 + (2 * ((d : ℕ) : ℤ)) • p.2 = 0 := by
        rw [← h]; simp only [g]; module
      have hc := (key hp _ _ (congrArg Prod.snd h')).1
      have hc' : (c : ℕ) = 0 ∨ (c : ℕ) = 2 := by have := c.2; omega
      rcases hc' with hc' | hc'
      · apply hq.2.2.1
        show (g p (c, d)).2 = 0
        simp [g, hc', hd0]
      · apply hq.2.2.2
        show (g p (c, d)).2 = (2 : ℤ) • (g p (a, b)).2
        have ha : (a : ℕ) % 2 = 1 := by
          by_contra hc
          obtain ⟨m, hm⟩ : ∃ m : ℕ, (a : ℕ) = 2 * m := ⟨(a : ℕ) / 2, by omega⟩
          apply hq.1
          have : (2 : ℤ) • g p (a, b) = 0 := by
            simp only [g, hm]; push_cast
            linear_combination (exp := 1) (m : ℤ) • h4 + ((b : ℕ) : ℤ) • h2
          exact congrArg Prod.snd this
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (a : ℕ) = 2 * m + 1 := ⟨(a : ℕ) / 2, by omega⟩
        have : g p (c, d) = (2 : ℤ) • g p (a, b) := by
          simp only [g, hm, hc', hd0]; push_cast
          linear_combination (exp := 1) -(m : ℤ) • h4 - ((b : ℕ) : ℤ) • h2
        exact congrArg Prod.snd this
  · rintro ⟨a, b, c, d, ⟨ha, hc, hd⟩, rfl, rfl⟩
    have hG : Good (g p (a, b), g p (c, d)) := by
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (a : ℕ) = 2 * m + 1 := ⟨(a : ℕ) / 2, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (c : ℕ) = 2 * k := ⟨(c : ℕ) / 2, by omega⟩
      refine ⟨fun h => ?_, ?_, fun h => ?_, fun h => ?_⟩
      · have h' : ((2 * ((a : ℕ) : ℤ)) • p.1 + (2 * ((b : ℕ) : ℤ)) • p.2).2 = 0 := by
          rw [← h]; simp only [g, Prod.snd_add, Prod.smul_snd]; module
        have := (key hp _ _ h').1
        omega
      · simp only [g, hk, hd]; push_cast
        linear_combination (exp := 1) (k : ℤ) • h4 + h2
      · have := (key hp ((c : ℕ) : ℤ) ((d : ℕ) : ℤ) h).2
        omega
      · have h' : ((((c : ℕ) : ℤ) - 2 * ((a : ℕ) : ℤ)) • p.1
            + (((d : ℕ) : ℤ) - 2 * ((b : ℕ) : ℤ)) • p.2).2 = 0 := by
          have h : (g p (c, d)).2 - (2 : ℤ) • (g p (a, b)).2 = 0 := sub_eq_zero.2 h
          rw [← h]; simp only [g, Prod.snd_add, Prod.smul_snd]; module
        have := (key hp _ _ h').2
        omega
    refine ⟨hG, ?_⟩
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (by rw [card_K hp, card_K hG])
    unfold K
    refine sup_le ?_ ?_
    · rw [AddSubgroup.zmultiples_le]; exact (mem_K_g hp _).2 ⟨_, rfl⟩
    · rw [AddSubgroup.zmultiples_le]; exact (mem_K_g hp _).2 ⟨_, rfl⟩

private lemma ncard_K : (K '' {p | Good p}).ncard = 168 := by
  classical
  have h : (K '' {p | Good p}) = ((Finset.univ.filter Good).image K : Finset _) := by
    ext x; simp
  rw [h, Set.ncard_coe_finset]
  have h1 := Finset.card_eq_sum_card_image K (Finset.univ.filter Good)
  have h2 : ∀ x ∈ (Finset.univ.filter Good).image K,
      ((Finset.univ.filter Good).filter fun q => K q = x).card = 8 := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro x ⟨p, hp, rfl⟩
    exact card_fiber hp
  rw [Finset.sum_congr rfl h2, card_Good, Finset.sum_const, smul_eq_mul] at h1
  omega


private abbrev V (n : ℕ) := (Fin (n + 1) → ZMod 2) × (Fin 3 → ZMod 8)

private abbrev D3 := (Fin 1 → ZMod 8) × (Fin 1 → ZMod 4) × (Fin 1 → ZMod 2)

private def fc {n : ℕ} (c : Fin (n + 1) → ZMod 2) : (Fin (n + 1) → ZMod 2) →+ ZMod 2 where
  toFun x := ∑ i, c i * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

private def mod4 : (Fin 3 → ZMod 8) →+ (Fin 3 → ZMod 4) :=
  (ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4)).toAddMonoidHom.compLeft (Fin 3)

private def red {n : ℕ} (c : Fin (n + 1) → ZMod 2) : V n →+ W := (fc c).prodMap mod4

private lemma red_fst {n : ℕ} (c : Fin (n + 1) → ZMod 2) (z : V n) : (red c z).1 = fc c z.1 := rfl
private lemma red_snd {n : ℕ} (c : Fin (n + 1) → ZMod 2) (z : V n) : (red c z).2 = mod4 z.2 := rfl

private lemma mod4_eq_zero (y : Fin 3 → ZMod 8) : mod4 y = 0 ↔ (2 : ℤ) • y = 0 := by
  have h : ∀ x : ZMod 8, (ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4)) x = 0 ↔
      (2 : ℤ) • x = 0 := by decide
  constructor
  · intro H; funext i; exact (h _).1 (congrFun H i)
  · intro H; funext i; exact (h _).2 (congrFun H i)

private lemma two_bin {m : ℕ} (x : Fin m → ZMod 2) : (2 : ℤ) • x = 0 := by
  have h : ∀ x : ZMod 2, (2 : ℤ) • x = 0 := by decide
  funext i; exact h _

private lemma eight_oct (x : Fin 3 → ZMod 8) : (8 : ℤ) • x = 0 := by
  have h : ∀ x : ZMod 8, (8 : ℤ) • x = 0 := by decide
  funext i; exact h _

private lemma fc_single {n : ℕ} (c : Fin (n + 1) → ZMod 2) (i : Fin (n + 1)) (t : ZMod 2) :
    fc c (Pi.single i t) = c i * t := by
  show ∑ j, c j * (Pi.single i t : Fin (n + 1) → ZMod 2) j = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

private lemma exists_one {n : ℕ} {c : Fin (n + 1) → ZMod 2} (hc : c ≠ 0) : ∃ i, c i = 1 := by
  by_contra h
  push Not at h
  have h01 : ∀ y : ZMod 2, y ≠ 1 → y = 0 := by decide
  exact hc (funext fun i => h01 _ (h i))

private lemma red_surj {n : ℕ} {c : Fin (n + 1) → ZMod 2} (hc : c ≠ 0) :
    Function.Surjective (red c) := by
  obtain ⟨i, hi⟩ := exists_one hc
  rintro ⟨t, y⟩
  have h : ∀ x : ZMod 4, ∃ z : ZMod 8,
      (ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4)) z = x := by decide
  choose l hl using h
  refine ⟨(Pi.single i t, fun j => l (y j)), Prod.ext ?_ ?_⟩
  · rw [red_fst, fc_single, hi, one_mul]
  · funext j; exact hl _

/-- A homomorphism that is injective on the 2-torsion of `D3` reaches every vector of order two. -/
private lemma tors_surj (Ψ : D3 →+ (Fin 3 → ZMod 8))
    (h : ∀ q : D3, (2 : ℤ) • q = 0 → Ψ q = 0 → q = 0) (y : Fin 3 → ZMod 8)
    (hy : (2 : ℤ) • y = 0) : ∃ q : D3, (2 : ℤ) • q = 0 ∧ Ψ q = y := by
  classical
  have h1 : (Finset.univ.filter fun q : D3 => (2 : ℤ) • q = 0).card = 8 := by
    have : (Finset.univ.filter fun q : (Fin 1 → ZMod 8) × (Fin 1 → ZMod 4) × (Fin 1 → ZMod 2) =>
      (2 : ℤ) • q.1 0 = 0 ∧ (2 : ℤ) • q.2.1 0 = 0 ∧ (2 : ℤ) • q.2.2 0 = 0).card = 8 := by
      decide +kernel
    refine Eq.trans ?_ this
    refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
    simp [Prod.ext_iff, funext_iff]
  have h2 : (Finset.univ.filter fun q : Fin 3 → ZMod 8 => (2 : ℤ) • q = 0).card = 8 := by
    have : (Finset.univ.filter fun q : Fin 3 → ZMod 8 => ∀ i, (2 : ℤ) • q i = 0).card = 8 := by
      decide +kernel
    refine Eq.trans ?_ this
    refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
    simp [funext_iff]
  have h3 : (Finset.univ.filter fun q : D3 => (2 : ℤ) • q = 0).image Ψ =
      (Finset.univ.filter fun q : Fin 3 → ZMod 8 => (2 : ℤ) • q = 0) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_univ _, by rw [← map_zsmul, hq.2, map_zero]⟩
    · rw [Finset.card_image_of_injOn, h1, h2]
      intro q hq q' hq' e
      have hq : (2 : ℤ) • q = 0 := by simpa using hq
      have hq' : (2 : ℤ) • q' = 0 := by simpa using hq'
      refine sub_eq_zero.1 (h _ (by rw [smul_sub, hq, hq', sub_zero]) ?_)
      rw [map_sub]; exact sub_eq_zero.2 e
  have : y ∈ (Finset.univ.filter fun q : D3 => (2 : ℤ) • q = 0).image Ψ := by
    rw [h3, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hy⟩
  obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 this
  exact ⟨q, (Finset.mem_filter.1 hq).2, hq'⟩

private lemma tors_form (q : D3) (hq : (2 : ℤ) • q = 0) :
    ∃ (a : Fin 1 → ZMod 8) (b : Fin 1 → ZMod 4), q = ((4 : ℤ) • a, (2 : ℤ) • b, q.2.2) := by
  have ha : ∀ x : ZMod 8, ∃ y : ZMod 8, (2 : ℤ) • x = 0 → x = (4 : ℤ) • y := by decide
  have hb : ∀ x : ZMod 4, ∃ y : ZMod 4, (2 : ℤ) • x = 0 → x = (2 : ℤ) • y := by decide
  choose A hA using ha
  choose B hB using hb
  refine ⟨fun i => A (q.1 i), fun i => B (q.2.1 i), Prod.ext ?_ (Prod.ext ?_ rfl)⟩
  · funext i; exact hA _ (congrFun (congrArg Prod.fst hq) i)
  · funext i; exact hB _ (congrFun (congrArg (fun z => z.2.1) hq) i)

private abbrev Dn (n : ℕ) :=
  (Fin n → ZMod 2) × (Fin 1 → ZMod 8) × (Fin 1 → ZMod 4) × (Fin 1 → ZMod 2)

/-- The binary part of a 2-torsion element of the last three factors is zero. -/
private lemma bin_zero {n : ℕ} (Φ : Dn n →+ V n) (h : ∀ t, (Φ (0, 0, 0, t)).1 = 0) (q : D3)
    (hq : (2 : ℤ) • q = 0) : (Φ (0, q)).1 = 0 := by
  obtain ⟨a, b, e⟩ := tors_form q hq
  have : ((0, q) : Dn n) = (2 : ℤ) • ((0, (2 : ℤ) • a, b, 0) : Dn n) + (0, 0, 0, q.2.2) := by
    rw [e]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp
    · show (4 : ℤ) • a = (2 : ℤ) • (2 : ℤ) • a + 0
      module
    · show (2 : ℤ) • b = (2 : ℤ) • b + 0
      module
    · show q.2.2 = (2 : ℤ) • 0 + q.2.2
      simp
  rw [this, map_add, map_zsmul, Prod.fst_add, h, Prod.smul_fst, two_bin, add_zero]

private lemma decomp {n : ℕ} (Φ : Dn n →+ V n) (s : Fin n → ZMod 2) (a : Fin 1 → ZMod 8)
    (b : Fin 1 → ZMod 4) (t : Fin 1 → ZMod 2) :
    Φ (s, a, b, t) = Φ (s, 0) + (((a 0).val : ℕ) : ℤ) • Φ (0, 1, 0, 0)
      + (((b 0).val : ℕ) : ℤ) • Φ (0, 0, 1, 0) + Φ (0, 0, 0, t) := by
  rw [← map_zsmul, ← map_zsmul, ← map_add, ← map_add, ← map_add]
  have h8 : ∀ x : ZMod 8, x = 0 + ((x.val : ℕ) : ℤ) • 1 + ((0 : ℕ) : ℤ) • 0 + 0 := by decide
  have h4 : ∀ x : ZMod 4, x = 0 + ((0 : ℕ) : ℤ) • 0 + ((x.val : ℕ) : ℤ) • 1 + 0 := by decide
  refine congrArg Φ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp
  · funext i; rw [Subsingleton.elim i 0]
    refine (h8 (a 0)).trans ?_
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, Pi.one_apply, smul_zero, Nat.cast_zero, add_zero, zero_add]
  · funext i; rw [Subsingleton.elim i 0]
    refine (h4 (b 0)).trans ?_
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, Pi.one_apply, smul_zero, Nat.cast_zero, add_zero, zero_add]
  · simp

/-- A nonzero functional has a kernel with `2 ^ n` elements, given by a linear parametrization. -/
private lemma ker_param {n : ℕ} {c : Fin (n + 1) → ZMod 2} (hc : c ≠ 0) :
    ∃ ι : (Fin n → ZMod 2) →+ (Fin (n + 1) → ZMod 2), Function.Injective ι ∧
      ∀ x, fc c x = 0 ↔ ∃ s, ι s = x := by
  let f : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (fc c).toZModLinearMap 2
  have hf : f ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := exists_one hc
    have h1 : fc c (Pi.single i 1) = 0 := LinearMap.congr_fun h (Pi.single i 1)
    rw [fc_single, hi] at h1
    exact absurd h1 (by decide)
  have hr : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hf), finrank_top, Module.finrank_self]
  have hk : Module.finrank (ZMod 2) (LinearMap.ker f) = n := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hr, Module.finrank_fin_fun] at this
    omega
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker f :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hk, Module.finrank_fin_fun])
  refine ⟨((LinearMap.ker f).subtype.comp e.toLinearMap).toAddMonoidHom, ?_, ?_⟩
  · exact (Submodule.subtype_injective _).comp e.injective
  · intro x
    constructor
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    · rintro ⟨s, rfl⟩
      exact (e s).2

/-- An injective linear map from dimension `n` to dimension `n + 1` has a kernel equation. -/
private lemma range_eqn {n : ℕ} (ψ : (Fin n → ZMod 2) →+ (Fin (n + 1) → ZMod 2))
    (hψ : Function.Injective ψ) :
    ∃ c : Fin (n + 1) → ZMod 2, c ≠ 0 ∧ ∀ x, fc c x = 0 ↔ ∃ s, ψ s = x := by
  let g : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) := ψ.toZModLinearMap 2
  have hg : Module.finrank (ZMod 2) (LinearMap.range g) = n := by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective g from hψ), Module.finrank_fin_fun]
  have hlt : LinearMap.range g < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top, Module.finrank_fin_fun] at hg
    omega
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hfc : ∀ x, fc (fun i => f (Pi.single i 1)) x = f x := by
    intro x
    have hx : f x = f (∑ i, (Pi.single i (x i) : Fin (n + 1) → ZMod 2)) := by
      rw [Finset.univ_sum_single]
    rw [hx, map_sum]
    show ∑ i, f (Pi.single i 1) * x i = ∑ i, f (Pi.single i (x i))
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : Fin (n + 1) → ZMod 2) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hc : (fun i => f (Pi.single i 1)) ≠ 0 := by
    intro h
    apply hf
    ext x
    have : f (Pi.single x 1) = 0 := congrFun h x
    simpa using this
  refine ⟨_, hc, fun x => ?_⟩
  obtain ⟨ι, hι, hι'⟩ := ker_param hc
  have hsub : Set.range ψ ⊆ Set.range ι := by
    rintro _ ⟨s, rfl⟩
    refine (hι' _).1 ?_
    rw [hfc]
    exact hle ⟨s, rfl⟩
  have heq : Set.range ψ = Set.range ι := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ hψ,
      Set.ncard_image_of_injective _ hι]
  rw [hι']
  exact (Set.ext_iff.1 heq x).symm

private lemma ofType_exists {n : ℕ} (C : AddSubgroup (V n))
    (φ : Dn n ≃+ C) (h3 : ∀ t, (φ (0, 0, 0, t)).val.1 = 0)
    (h0 : ∀ s, (φ (s, 0, 0, 0)).val.1 = 0 → s = 0) :
    ∃ c : Fin (n + 1) → ZMod 2, c ≠ 0 ∧ ∃ p : W × W, Good p ∧ C = (K p).comap (red c) := by
  let Φ : Dn n →+ V n := C.subtype.comp φ.toAddMonoidHom
  have hinj : ∀ q, Φ q = 0 → q = 0 := by
    intro q hq
    have : φ q = 0 := Subtype.ext hq
    exact (map_eq_zero_iff φ φ.injective).1 this
  have hmem : ∀ q, Φ q ∈ C := fun q => (φ q).2
  have hsur : ∀ z ∈ C, ∃ q, Φ q = z := by
    intro z hz
    exact ⟨φ.symm ⟨z, hz⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)⟩
  have hbin := bin_zero Φ h3
  -- every vector of order two with zero binary part is in the code
  have htors : ∀ y : Fin 3 → ZMod 8, (2 : ℤ) • y = 0 → ((0, y) : V n) ∈ C := by
    intro y hy
    let Ψ : D3 →+ (Fin 3 → ZMod 8) :=
      (AddMonoidHom.snd _ _).comp (Φ.comp (AddMonoidHom.inr (Fin n → ZMod 2) D3))
    obtain ⟨q, hq, hqy⟩ := tors_surj Ψ (fun q hq h => by
      have : Φ (0, q) = 0 := Prod.ext (hbin q hq) h
      exact congrArg Prod.snd (hinj _ this)) y hy
    have : Φ (0, q) = (0, y) := Prod.ext (hbin q hq) hqy
    rw [← this]; exact hmem _
  let ψ : (Fin n → ZMod 2) →+ (Fin (n + 1) → ZMod 2) :=
    (AddMonoidHom.fst _ _).comp (Φ.comp (AddMonoidHom.inl (Fin n → ZMod 2) D3))
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    exact h0 s hs
  obtain ⟨c, hc, hker⟩ := range_eqn ψ hψ
  refine ⟨c, hc, (red c (Φ (0, 1, 0, 0)), red c (Φ (0, 0, 1, 0))), ?_, ?_⟩
  · -- the images of the two generators
    have hz : ∀ z : V n, fc c z.1 = 0 → (2 : ℤ) • z.2 = 0 → red c z = 0 := fun z h1 h2 =>
      Prod.ext h1 ((mod4_eq_zero _).2 h2)
    have hcore : ∀ a b : ℤ, (a • red c (Φ (0, 1, 0, 0)) + b • red c (Φ (0, 0, 1, 0))).2 = 0 →
        (2 * a : ZMod 8) = 0 ∧ (2 * b : ZMod 4) = 0 := by
      intro a b h
      have h' : red c (a • Φ (0, 1, 0, 0) + b • Φ (0, 0, 1, 0)) =
          a • red c (Φ (0, 1, 0, 0)) + b • red c (Φ (0, 0, 1, 0)) := by
        rw [map_add, map_zsmul, map_zsmul]
      rw [← h', red_snd, mod4_eq_zero] at h
      have h2 : (2 : ℤ) • (a • Φ (0, 1, 0, 0) + b • Φ (0, 0, 1, 0)) = 0 :=
        Prod.ext (two_bin _) h
      have h3' : Φ ((2 : ℤ) • (a • (0, 1, 0, 0) + b • (0, 0, 1, 0))) = 0 := by
        rw [map_zsmul, map_add, map_zsmul, map_zsmul, h2]
      have h4 := hinj _ h3'
      have h5 := congrFun (congrArg (fun z => z.2.1) h4) 0
      have h6 := congrFun (congrArg (fun z => z.2.2.1) h4) 0
      constructor
      · simpa using h5
      · simpa using h6
    refine ⟨fun h => ?_, ?_, fun h => ?_, fun h => ?_⟩
    · have := (hcore 2 0 (by simpa using h)).1
      exact absurd this (by decide)
    · show (2 : ℤ) • red c (Φ (0, 0, 1, 0)) = 0
      rw [← map_zsmul]
      refine hz _ ?_ ?_
      · rw [Prod.smul_fst, two_bin, map_zero]
      · have h4 : (2 : ℤ) • (2 : ℤ) • ((0, 0, 1, 0) : Dn n) = 0 := by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
          · simp
          · simp
          · funext i; exact (by decide : (2 : ℤ) • (2 : ℤ) • (1 : ZMod 4) = 0)
          · simp
        have : (2 : ℤ) • (2 : ℤ) • Φ (0, 0, 1, 0) = 0 := by
          rw [← map_zsmul, ← map_zsmul, h4, map_zero]
        exact congrArg Prod.snd this
    · have := (hcore 0 1 (by simpa using h)).2
      exact absurd this (by decide)
    · have := (hcore (-2) 1 (by
        have h : (red c (Φ (0, 0, 1, 0))).2 = (2 : ℤ) • (red c (Φ (0, 1, 0, 0))).2 := h
        rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, h]; module)).2
      exact absurd this (by decide)
  · have hs0 : ∀ s, red c (Φ (s, 0)) = 0 := by
      intro s
      refine Prod.ext ((hker _).2 ⟨s, rfl⟩) ((mod4_eq_zero _).2 ?_)
      have : (2 : ℤ) • Φ (s, 0) = 0 := by
        rw [← map_zsmul]
        have : (2 : ℤ) • ((s, 0) : Dn n) = 0 := by
          show ((2 : ℤ) • s, (2 : ℤ) • (0 : D3)) = 0
          rw [two_bin, smul_zero]; rfl
        rw [this, map_zero]
      exact congrArg Prod.snd this
    have ht0 : ∀ t, red c (Φ (0, 0, 0, t)) = 0 := by
      intro t
      refine Prod.ext ?_ ((mod4_eq_zero _).2 ?_)
      · rw [red_fst, show (Φ (0, 0, 0, t)).1 = 0 from h3 t]; exact map_zero _
      · have : (2 : ℤ) • Φ (0, 0, 0, t) = 0 := by
          rw [← map_zsmul]
          have : (2 : ℤ) • ((0, 0, 0, t) : Dn n) = 0 := by
            show ((2 : ℤ) • (0 : Fin n → ZMod 2), (2 : ℤ) • (0 : Fin 1 → ZMod 8),
              (2 : ℤ) • (0 : Fin 1 → ZMod 4), (2 : ℤ) • t) = 0
            rw [smul_zero, smul_zero, smul_zero, two_bin]; rfl
          rw [this, map_zero]
        exact congrArg Prod.snd this
    have hle : (red c).ker ≤ C := by
      intro z hz
      have hz : red c z = 0 := hz
      obtain ⟨s, hs⟩ := (hker z.1).1 (congrArg Prod.fst hz)
      have h2 : (2 : ℤ) • z.2 = 0 := (mod4_eq_zero _).1 (congrArg Prod.snd hz)
      have h2' : (2 : ℤ) • (Φ (s, 0)).2 = 0 := (mod4_eq_zero _).1 (congrArg Prod.snd (hs0 s))
      have : z = Φ (s, 0) + (0, z.2 - (Φ (s, 0)).2) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_add, add_zero]; exact hs.symm
        · rw [Prod.snd_add]; exact (add_sub_cancel _ _).symm
      rw [this]
      exact C.add_mem (hmem _) (htors _ (by rw [smul_sub, h2, h2', sub_zero]))
    have hmap : C.map (red c) = K (red c (Φ (0, 1, 0, 0)), red c (Φ (0, 0, 1, 0))) := by
      ext x
      rw [mem_K]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨⟨s, a, b, t⟩, rfl⟩ := hsur z hz
        refine ⟨(((a 0).val : ℕ) : ℤ), (((b 0).val : ℕ) : ℤ), ?_⟩
        rw [decomp Φ s a b t, map_add, map_add, map_add, hs0, ht0, map_zsmul, map_zsmul, zero_add, add_zero]
      · rintro ⟨a, b, rfl⟩
        refine ⟨a • Φ (0, 1, 0, 0) + b • Φ (0, 0, 1, 0),
          C.add_mem (C.zsmul_mem (hmem _) _) (C.zsmul_mem (hmem _) _), ?_⟩
        rw [map_add, map_zsmul, map_zsmul]
    rw [← hmap, AddSubgroup.comap_map_eq_self hle]

private def lift1 {n k : ℕ} (z : V n) (hz : (k : ℤ) • z = 0) : ZMod k →+ V n :=
  ZMod.lift k ⟨zmultiplesHom (V n) z, by simpa using hz⟩

private lemma lift1_apply {n k : ℕ} [NeZero k] (z : V n) (hz : (k : ℤ) • z = 0) (x : ZMod k) :
    lift1 z hz x = ((x.val : ℕ) : ℤ) • z := by
  have hx : x = (((x.val : ℕ) : ℤ) : ZMod k) := by simp
  conv_lhs => rw [hx]
  unfold lift1
  rw [ZMod.lift_coe]
  simp

private lemma exists_ofType {n : ℕ} {c : Fin (n + 1) → ZMod 2} (hc : c ≠ 0) {p : W × W}
    (hp : Good p) : ∃ φ : Dn n ≃+ (K p).comap (red c),
      (∀ t, (φ (0, 0, 0, t)).val.1 = 0) ∧ (∀ s, (φ (s, 0, 0, 0)).val.1 = 0 → s = 0) := by
  classical
  obtain ⟨ι, hι, hker⟩ := ker_param hc
  obtain ⟨e1, he1⟩ := red_surj hc p.1
  obtain ⟨e2, he2⟩ := red_surj hc p.2
  have h28 : ∀ z : V n, (2 : ℤ) • z.2 = 0 → (2 : ℤ) • z = 0 := fun z h => Prod.ext (two_bin _) h
  have h81 : ((8 : ℕ) : ℤ) • e1 = 0 := by
    refine Prod.ext ?_ (eight_oct _)
    show (8 : ℤ) • e1.1 = 0
    rw [show (8 : ℤ) = 4 * 2 by norm_num, mul_smul, two_bin, smul_zero]
  have h42 : ((4 : ℕ) : ℤ) • e2 = 0 := by
    have h1 : (red c ((2 : ℤ) • e2)).2 = 0 := by
      rw [map_zsmul, he2, hp.2.1]; rfl
    have h2 := h28 ((2 : ℤ) • e2) ((mod4_eq_zero ((2 : ℤ) • e2).2).1 h1)
    rw [← h2, smul_smul]; rfl
  -- the third generator
  obtain ⟨y, hy2, hy⟩ : ∃ y : Fin 3 → ZMod 8, (2 : ℤ) • y = 0 ∧
      y ∉ ({0, (4 : ℤ) • e1.2, (2 : ℤ) • e2.2, (4 : ℤ) • e1.2 + (2 : ℤ) • e2.2} :
        Finset (Fin 3 → ZMod 8)) := by
    have h2 : (Finset.univ.filter fun q : Fin 3 → ZMod 8 => (2 : ℤ) • q = 0).card = 8 := by
      have : (Finset.univ.filter fun q : Fin 3 → ZMod 8 => ∀ i, (2 : ℤ) • q i = 0).card = 8 := by
        decide +kernel
      refine Eq.trans ?_ this
      refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
      simp [funext_iff]
    obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({0, (4 : ℤ) • e1.2, (2 : ℤ) • e2.2, (4 : ℤ) • e1.2 + (2 : ℤ) • e2.2} :
        Finset (Fin 3 → ZMod 8)))
      (t := Finset.univ.filter fun q : Fin 3 → ZMod 8 => (2 : ℤ) • q = 0)
      (lt_of_le_of_lt Finset.card_le_four (by rw [h2]; norm_num))
    exact ⟨y, (Finset.mem_filter.1 hy).2, hy'⟩
  have h23 : ((2 : ℕ) : ℤ) • ((0, y) : V n) = 0 := h28 _ hy2
  let Φ : Dn n →+ V n :=
    (((AddMonoidHom.inl _ _).comp ι).comp (AddMonoidHom.fst _ _)) +
    ((lift1 e1 h81).comp ((Pi.evalAddMonoidHom (fun _ : Fin 1 => ZMod 8) 0).comp
      ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)))) +
    ((lift1 e2 h42).comp ((Pi.evalAddMonoidHom (fun _ : Fin 1 => ZMod 4) 0).comp
      ((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))))) +
    ((lift1 (0, y) h23).comp ((Pi.evalAddMonoidHom (fun _ : Fin 1 => ZMod 2) 0).comp
      ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))))
  have hΦ : ∀ s a b t, Φ (s, a, b, t) = (ι s, 0) + (((a 0).val : ℕ) : ℤ) • e1
      + (((b 0).val : ℕ) : ℤ) • e2 + (((t 0).val : ℕ) : ℤ) • (0, y) := by
    intro s a b t
    show ((ι s, 0) : V n) + lift1 e1 h81 (a 0) + lift1 e2 h42 (b 0) + lift1 (0, y) h23 (t 0) = _
    rw [lift1_apply, lift1_apply, lift1_apply]
  have hιred : ∀ s, red c ((ι s, 0) : V n) = 0 := fun s =>
    Prod.ext ((hker _).2 ⟨s, rfl⟩) (map_zero mod4)
  have hyred : red c ((0, y) : V n) = 0 := Prod.ext (map_zero (fc c)) ((mod4_eq_zero _).2 hy2)
  have hred : ∀ s a b t, red c (Φ (s, a, b, t)) =
      (((a 0).val : ℕ) : ℤ) • p.1 + (((b 0).val : ℕ) : ℤ) • p.2 := by
    intro s a b t
    rw [hΦ, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hιred, hyred, he1, he2,
      zero_add, smul_zero, add_zero]
  have hinj : ∀ q, Φ q = 0 → q = 0 := by
    rintro ⟨s, a, b, t⟩ h
    have h1 := hred s a b t
    rw [h, map_zero] at h1
    obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := key hp _ _ (congrArg Prod.snd h1.symm)
    have h2 := hΦ s a b t
    rw [h, hm, hk] at h2
    have h3 : (4 * m) • e1.2 + (2 * k) • e2.2 + (((t 0).val : ℕ) : ℤ) • y = 0 := by
      have := congrArg Prod.snd h2
      have h' : (0 : Fin 3 → ZMod 8) = 0 + (4 * m) • e1.2 + (2 * k) • e2.2
        + (((t 0).val : ℕ) : ℤ) • y := this
      rw [h', zero_add]
    have hm2 : m = 0 ∨ m = 1 := by have := ZMod.val_lt (a 0); omega
    have hk2 : k = 0 ∨ k = 1 := by have := ZMod.val_lt (b 0); omega
    have h4y : (4 : ℤ) • e2.2 = 0 := congrArg Prod.snd h42
    have h8y := eight_oct e1.2
    have ht : (t 0).val = 0 := by
      by_contra hne
      have ht1 : (((t 0).val : ℕ) : ℤ) = 1 := by have := ZMod.val_lt (t 0); omega
      rw [ht1] at h3
      apply hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm2 with rfl | rfl <;> rcases hk2 with rfl | rfl
      · left; linear_combination (exp := 1) h3
      · right; right; left; linear_combination (exp := 1) h3 - h4y
      · right; left; linear_combination (exp := 1) h3 - h8y
      · right; right; right; linear_combination (exp := 1) h3 - h8y - h4y
    have hY : (2 : ℤ) • ((2 * m) • e1 + k • e2).2 = 0 := by
      rw [ht] at h3
      rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd]
      linear_combination (exp := 1) h3
    have h5 : (red c ((2 * m) • e1 + k • e2)).2 = 0 := (mod4_eq_zero _).2 hY
    rw [map_add, map_zsmul, map_zsmul, he1, he2] at h5
    obtain ⟨h6, h7⟩ := key hp _ _ h5
    have hm0 : m = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hm0 hk0
    have ha : a = 0 := by
      funext i; rw [Subsingleton.elim i 0]; exact (ZMod.val_eq_zero _).1 (by omega)
    have hb : b = 0 := by
      funext i; rw [Subsingleton.elim i 0]; exact (ZMod.val_eq_zero _).1 (by omega)
    have ht' : t = 0 := by
      funext i; rw [Subsingleton.elim i 0]; exact (ZMod.val_eq_zero _).1 ht
    have hs : s = 0 := by
      have h' := congrArg Prod.fst h2
      rw [ht] at h'
      have h' : (0 : Fin (n + 1) → ZMod 2) = ι s + (4 * 0 : ℤ) • e1.1 + (2 * 0 : ℤ) • e2.1
        + ((0 : ℕ) : ℤ) • 0 := h'
      refine (map_eq_zero_iff ι hι).1 ?_
      rw [h']; simp
    rw [ha, hb, ht', hs]; rfl
  have h3 : ∀ t, (Φ (0, 0, 0, t)).1 = 0 := by
    intro t
    rw [hΦ]; simp
  have hmem : ∀ q, Φ q ∈ (K p).comap (red c) := by
    rintro ⟨s, a, b, t⟩
    rw [AddSubgroup.mem_comap, hred, mem_K]
    exact ⟨_, _, rfl⟩
  have hsur : ∀ z ∈ (K p).comap (red c), ∃ q, Φ q = z := by
    intro z hz
    rw [AddSubgroup.mem_comap, mem_K] at hz
    obtain ⟨a, b, hab⟩ := hz
    let z' : V n := z - a • e1 - b • e2
    have hz' : red c z' = 0 := by
      show red c (z - a • e1 - b • e2) = 0
      rw [map_sub, map_sub, map_zsmul, map_zsmul, he1, he2, ← hab]; abel
    obtain ⟨s, hs⟩ := (hker z'.1).1 (congrArg Prod.fst hz')
    have hz2 : (2 : ℤ) • z'.2 = 0 := (mod4_eq_zero _).1 (congrArg Prod.snd hz')
    let Ψ : D3 →+ (Fin 3 → ZMod 8) :=
      (AddMonoidHom.snd _ _).comp (Φ.comp (AddMonoidHom.inr (Fin n → ZMod 2) D3))
    have hbin := bin_zero Φ h3
    obtain ⟨q, hq, hqy⟩ := tors_surj Ψ (fun q hq h => by
      have : Φ (0, q) = 0 := Prod.ext (hbin q hq) h
      exact congrArg Prod.snd (hinj _ this)) z'.2 hz2
    have h1 : Φ (0, q) = (0, z'.2) := Prod.ext (hbin q hq) hqy
    have h2 : Φ (s, 0) = (ι s, 0) := by
      have := hΦ s 0 0 0
      rw [show ((s, 0) : Dn n) = (s, 0, 0, 0) from rfl, this]; simp
    have ha : Φ (0, 1, 0, 0) = e1 := by
      rw [hΦ]
      have : (((1 : Fin 1 → ZMod 8) 0).val : ℕ) = 1 := by decide
      rw [this]; simp
    have hb : Φ (0, 0, 1, 0) = e2 := by
      rw [hΦ]
      have : (((1 : Fin 1 → ZMod 4) 0).val : ℕ) = 1 := by decide
      rw [this]; simp
    refine ⟨a • (0, 1, 0, 0) + b • (0, 0, 1, 0) + (s, 0) + (0, q), ?_⟩
    rw [map_add, map_add, map_add, map_zsmul, map_zsmul, ha, hb, h1, h2, add_assoc]
    have : ((ι s, 0) : V n) + (0, z'.2) = z' := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_add, add_zero]; exact hs
      · rw [Prod.snd_add, zero_add]
    rw [this]
    show a • e1 + b • e2 + (z - a • e1 - b • e2) = z
    abel
  let Φ' : Dn n →+ (K p).comap (red c) := Φ.codRestrict _ hmem
  have hbij : Function.Bijective Φ' := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      exact hinj q (congrArg Subtype.val hq)
    · rintro ⟨z, hz⟩
      obtain ⟨q, hq⟩ := hsur z hz
      exact ⟨q, Subtype.ext hq⟩
  refine ⟨AddEquiv.ofBijective Φ' hbij, h3, ?_⟩
  intro s hs
  have hs : (Φ (s, 0, 0, 0)).1 = 0 := hs
  rw [hΦ] at hs
  refine (map_eq_zero_iff ι hι).1 ?_
  simpa using hs

private lemma comap_inj {n : ℕ} {c c' : Fin (n + 1) → ZMod 2} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {p p' : W × W} (hp : Good p) (hp' : Good p')
    (h : (K p).comap (red c) = (K p').comap (red c')) : c = c' ∧ K p = K p' := by
  have aux : ∀ {c c' : Fin (n + 1) → ZMod 2} {p p' : W × W}, Good p' →
      (K p).comap (red c) = (K p').comap (red c') → ∀ x, fc c x = 0 → fc c' x = 0 := by
    intro c c' p p' hp' h x hx
    have h1 : ((x, 0) : V n) ∈ (K p).comap (red c) := by
      rw [AddSubgroup.mem_comap]
      have : red c ((x, 0) : V n) = 0 := Prod.ext hx (map_zero mod4)
      rw [this]; exact (K p).zero_mem
    rw [h, AddSubgroup.mem_comap, mem_K] at h1
    obtain ⟨a, b, hab⟩ := h1
    have h2 : (a • p'.1 + b • p'.2).2 = 0 := by
      rw [hab]; exact map_zero mod4
    obtain ⟨⟨m, rfl⟩, ⟨k, rfl⟩⟩ := key hp' _ _ h2
    have h3 : red c' ((x, 0) : V n) = 0 := by
      rw [← hab]
      linear_combination (exp := 1) m • four_smul p'.1 + k • hp'.2.1
    exact congrArg Prod.fst h3
  have hcc : c = c' := by
    funext i
    have h01 : ∀ u v : ZMod 2, (u = 0 → v = 0) → (v = 0 → u = 0) → u = v := by decide
    refine h01 _ _ (fun h0 => ?_) (fun h0 => ?_)
    · have := aux hp' h (Pi.single i 1) (by rw [fc_single, h0, zero_mul])
      rwa [fc_single, mul_one] at this
    · have := aux hp h.symm (Pi.single i 1) (by rw [fc_single, h0, zero_mul])
      rwa [fc_single, mul_one] at this
  subst hcc
  exact ⟨rfl, AddSubgroup.comap_injective (red_surj hc) h⟩

private lemma count (n : ℕ) :
    {C : AddSubgroup (V n) | ∃ φ : Dn n ≃+ C, (∀ t, (φ (0, 0, 0, t)).val.1 = 0) ∧
      (∀ s, (φ (s, 0, 0, 0)).val.1 = 0 → s = 0)}.ncard = (2 ^ (n + 1) - 1) * 168 := by
  have h : {C : AddSubgroup (V n) | ∃ φ : Dn n ≃+ C, (∀ t, (φ (0, 0, 0, t)).val.1 = 0) ∧
      (∀ s, (φ (s, 0, 0, 0)).val.1 = 0 → s = 0)} =
      (fun x : (Fin (n + 1) → ZMod 2) × AddSubgroup W => x.2.comap (red x.1)) ''
        ({0}ᶜ ×ˢ (K '' {p | Good p})) := by
    ext C
    constructor
    · rintro ⟨φ, h1, h2⟩
      obtain ⟨c, hc, p, hp, rfl⟩ := ofType_exists C φ h1 h2
      exact ⟨(c, K p), ⟨hc, p, hp, rfl⟩, rfl⟩
    · rintro ⟨⟨c, H⟩, ⟨hc, p, hp, rfl⟩, rfl⟩
      exact exists_ofType hc hp
  rw [h, Set.InjOn.ncard_image, Set.ncard_prod, ncard_K, Set.ncard_compl, Set.ncard_singleton,
    Nat.card_eq_fintype_card]
  · simp
  · rintro ⟨c, H⟩ ⟨hc, p, hp, rfl⟩ ⟨c', H'⟩ ⟨hc', p', hp', rfl⟩ e
    obtain ⟨h1, h2⟩ := comap_inj hc hc' hp hp' e
    exact Prod.ext h1 h2

end OMA.P_oeis_a226265_c2

open OMA.S_oeis_a226265_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a226265_c2.main := by
  have ha : ∀ n, a n = (2 ^ (n + 1) - 1) * 168 := OMA.P_oeis_a226265_c2.count
  have hz : ∀ n, (a n : ℤ) = 168 * (2 ^ (n + 1) - 1) := by
    intro n
    rw [ha, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]
    push_cast; ring
  refine ⟨fun n _ => by rw [hz, add_comm], fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, hz, hz, hz]
    ring
  · have h2 : (2 : PowerSeries ℤ) = C 2 := (map_ofNat C 2).symm
    have h3 : (3 : PowerSeries ℤ) = C 3 := (map_ofNat C 3).symm
    have e1 : (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * ((1 - X) * (1 - 2 * X))
        = (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
          - C 3 * ((PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * X)
          + C 2 * ((PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * X * X) := by
      rw [← h2, ← h3]; ring
    have e2 : (168 : PowerSeries ℤ) * X * (3 - 2 * X) = C 504 * X - C 336 * (X * X) := by
      rw [show (C (504 : ℤ) : PowerSeries ℤ) = 504 from map_ofNat C 504,
        show (C (336 : ℤ) : PowerSeries ℤ) = 336 from map_ofNat C 336]
      ring
    rw [e1, e2]
    ext n
    rw [map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    rcases n with _ | _ | _ | n
    · simp
    · simp only [hz, coeff_succ_mul_X, coeff_zero_mul_X, coeff_mk]
      norm_num
    · simp only [hz, coeff_succ_mul_X, coeff_mk, coeff_X]
      norm_num
    · have h5 : ¬ n + 1 + 1 = 1 := by omega
      have h6 : ¬ n + 1 + 1 + 1 = 1 := by omega
      simp only [hz, coeff_succ_mul_X, coeff_mk, coeff_X, h5, h6, if_false, Nat.succ_ne_zero]
      ring
