import OMAReductions.R_opg_concavity_of_van_der_waerden_numbers_R1

-- Reduction opg-concavity-of-van-der-waerden-numbers.R1.H2.R2 of step opg-concavity-of-van-der-waerden-numbers.R1.H2
-- Credit: @thehalvo

namespace OMA.R_opg_concavity_of_van_der_waerden_numbers_R1_H2_R2

open OMA.S_opg_concavity_of_van_der_waerden_numbers
open OMA.R_opg_concavity_of_van_der_waerden_numbers_R1
open Finset

/- A failure of concavity at n = w k l gives a colouring avoiding red
length k + 1 and blue length l minus one. Choose it with as many red
points as possible. Keep its blue points and ask which red points can
be changed without producing blue length l.

Individual obstructions give a set D. If D contains a red progression
of length k, each term has an interior witness with constrained step.
Otherwise remove D from consideration. A minimal incompatible family
of the remaining progression constraints must expand strictly and
have simultaneous private witnesses.

The use of red recolouring was also suggested by note 2358104.
Here the obstruction uses minimal families and Hall's theorem. -/

/- A clause (b,e) asks that some point of e have final colour b.
If the clauses are minimally incompatible, no nonempty set of active
points can offer distinct representatives to all its incident clauses.
Otherwise those representatives repair a solution of the other clauses. -/

theorem no_incident_matching {C : Finset (Bool × Finset ℕ)}
    (bad : ¬ ∃ g : ℕ → Bool, ∀ e ∈ C, ∃ x ∈ e.2, g x = e.1)
    (minimal : ∀ D ⊂ C, ∃ g : ℕ → Bool, ∀ e ∈ D, ∃ x ∈ e.2, g x = e.1)
    {X : Finset ℕ} (hne : X.Nonempty) (hsub : X ⊆ C.biUnion Prod.snd) :
    let I := C.filter fun e => (e.2 ∩ X).Nonempty
    ¬ ∃ f : I → ℕ, Function.Injective f ∧ ∀ i : I, f i ∈ i.val.2 ∩ X := by
  classical
  intro I m
  obtain ⟨f, hi, hf⟩ := m
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp (hsub hx)
  have hI : e ∈ I := mem_filter.mpr ⟨he, x, mem_inter.mpr ⟨hxe, hx⟩⟩
  obtain ⟨g, hg⟩ := minimal (C \ I)
    ⟨sdiff_subset, fun h => (mem_sdiff.mp (h he)).2 hI⟩
  let G (y : ℕ) := if h : ∃ i, f i = y then h.choose.val.1 else g y
  apply bad
  refine ⟨G, fun d hd => ?_⟩
  by_cases h : d ∈ I
  · let i : I := ⟨d, h⟩
    have hx' : ∃ j, f j = f i := ⟨i, rfl⟩
    refine ⟨f i, (mem_inter.mp (hf i)).1, ?_⟩
    unfold G
    rw [dif_pos hx', hi hx'.choose_spec]
  · obtain ⟨y, hy, hgy⟩ := hg d (mem_sdiff.mpr ⟨hd, h⟩)
    refine ⟨y, hy, ?_⟩
    have hn : ¬ ∃ j, f j = y := by
      rintro ⟨j, rfl⟩
      exact h (mem_filter.mpr ⟨hd, f j, mem_inter.mpr ⟨hy, (mem_inter.mp (hf j)).2⟩⟩)
    exact (dif_neg hn).trans hgy

/- Strict expansion, including the bound of Tarsi when X is the entire support. -/
theorem strict_expansion {C : Finset (Bool × Finset ℕ)}
    (bad : ¬ ∃ g : ℕ → Bool, ∀ e ∈ C, ∃ x ∈ e.2, g x = e.1)
    (minimal : ∀ D ⊂ C, ∃ g : ℕ → Bool, ∀ e ∈ D, ∃ x ∈ e.2, g x = e.1)
    (X : Finset ℕ) (hne : X.Nonempty) (hsub : X ⊆ C.biUnion Prod.snd) :
    X.card < (C.filter fun e => (e.2 ∩ X).Nonempty).card := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    let I := C.filter fun e => (e.2 ∩ X).Nonempty
    have h := no_incident_matching bad minimal hne hsub
    change ¬ ∃ f : I → ℕ, Function.Injective f ∧ ∀ i : I, f i ∈ i.val.2 ∩ X at h
    rw [← Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun i : I => i.val.2 ∩ X)] at h
    push Not at h
    obtain ⟨J, hJ⟩ := h
    let N := J.biUnion fun i => i.val.2 ∩ X
    let E := J.image Subtype.val
    change N.card < J.card at hJ
    have hE : E ⊆ I := by
      intro d hd
      obtain ⟨i, _, rfl⟩ := mem_image.mp hd
      exact i.property
    have cE : E.card = J.card := card_image_of_injective _ Subtype.val_injective
    have hN : N ⊆ X := by
      intro x hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hi).2
    have hnp : N.Nonempty := by
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < J.card by omega)
      obtain ⟨x, hx⟩ := (mem_filter.mp i.property).2
      exact ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩
    have sizeX := card_sdiff_of_subset hN
    have sizeI := card_sdiff_of_subset hE
    have hcount := card_le_card hE
    have hcount' := card_le_card hN
    change X.card < I.card
    by_contra! hle
    have proper : X \ N ⊂ X := by
      obtain ⟨x, hx⟩ := hnp
      exact ⟨sdiff_subset, fun s => (mem_sdiff.mp (s (hN hx))).2 hx⟩
    have hrec := ih (X \ N) proper (card_pos.mp (by omega)) (sdiff_subset.trans hsub)
    have hi : (C.filter fun d => (d.2 ∩ (X \ N)).Nonempty) ⊆ I \ E := by
      intro d hd
      obtain ⟨hd, x, hx⟩ := mem_filter.mp hd
      obtain ⟨hxd, hxn⟩ := mem_inter.mp hx
      obtain ⟨hxx, hnot⟩ := mem_sdiff.mp hxn
      have hxd' : x ∈ d.2 ∩ X := mem_inter.mpr ⟨hxd, hxx⟩
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hd, x, hxd'⟩, ?_⟩
      intro hde
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hde
      exact hnot (mem_biUnion.mpr ⟨i, hi, hxd'⟩)
    have : (X \ N).card < (I \ E).card := hrec.trans_le (card_le_card hi)
    omega

/- All private witnesses for a clause can use the same auxiliary colouring.
In particular the opposite witnesses at different points are distinct. -/
theorem private_neighbours {C : Finset (Bool × Finset ℕ)}
    (bad : ¬ ∃ g : ℕ → Bool, ∀ e ∈ C, ∃ x ∈ e.2, g x = e.1)
    (minimal : ∀ D ⊂ C, ∃ g : ℕ → Bool, ∀ e ∈ D, ∃ x ∈ e.2, g x = e.1)
    (e : Bool × Finset ℕ) (he : e ∈ C) :
    ∃ g : ℕ → Bool, (∀ x ∈ e.2, g x ≠ e.1) ∧
      (∀ d ∈ C, d ≠ e → ∃ y ∈ d.2, g y = d.1) ∧
      ∀ x ∈ e.2, ∃ f ∈ C, f.1 ≠ e.1 ∧ f.2 ∩ e.2 = {x} ∧
        ∀ y ∈ f.2, y ≠ x → g y = e.1 := by
  classical
  obtain ⟨g, hg⟩ := minimal (C.erase e) (erase_ssubset he)
  have he' (x) (hx : x ∈ e.2) : g x ≠ e.1 := by
    intro hx'
    apply bad
    refine ⟨g, fun d hd => ?_⟩
    by_cases h : d = e
    · subst d
      exact ⟨x, hx, hx'⟩
    · exact hg d (mem_erase.mpr ⟨h, hd⟩)
  refine ⟨g, he', fun d hd h => hg d (mem_erase.mpr ⟨h, hd⟩), fun x hx => ?_⟩
  let G := Function.update g x e.1
  have hG : ¬ ∀ d ∈ C, ∃ y ∈ d.2, G y = d.1 := fun h => bad ⟨G, h⟩
  push Not at hG
  obtain ⟨f, hf, hmiss⟩ := hG
  have hfx : G x = e.1 := Function.update_self x e.1 g
  have hne : f ≠ e := by
    rintro rfl
    exact hmiss x hx hfx
  obtain ⟨z, hz, hgz⟩ := hg f (mem_erase.mpr ⟨hne, hf⟩)
  have hz' : z = x := by
    by_contra h
    exact hmiss z hz ((Function.update_of_ne h e.1 g).trans hgz)
  subst z
  have hdiff : f.1 ≠ e.1 := fun h => hmiss x hz (hfx.trans h.symm)
  have other (y) (hy : y ∈ f.2) (hne' : y ≠ x) : g y = e.1 := by
    have hbad : g y ≠ f.1 := fun h =>
      hmiss y hy ((Function.update_of_ne hne' e.1 g).trans h)
    revert hbad hdiff
    generalize g y = u, f.1 = v, e.1 = w
    cases u <;> cases v <;> cases w <;> decide
  refine ⟨f, hf, hdiff, ?_, other⟩
  ext y
  simp only [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hy, hy'⟩
    exact Classical.byContradiction fun h => he' y hy' (other y hy h)
  · rintro rfl
    exact ⟨hz, hx⟩

theorem core_exists (X : Finset ℕ) (p : Bool × Finset ℕ → Prop)
    (force : ∀ g : ℕ → Bool, ∃ e : Bool × Finset ℕ,
      e.2 ⊆ X ∧ p e ∧ ∀ x ∈ e.2, g x ≠ e.1) :
    ∃ C : Finset (Bool × Finset ℕ), C.Nonempty ∧ (∀ e ∈ C, p e) ∧
      (¬ ∃ g : ℕ → Bool, ∀ e ∈ C, ∃ x ∈ e.2, g x = e.1) ∧
      ∀ D ⊂ C, ∃ g : ℕ → Bool, ∀ e ∈ D, ∃ x ∈ e.2, g x = e.1 := by
  classical
  let A := ((univ : Finset Bool) ×ˢ X.powerset).filter p
  let S := A.powerset.filter fun C =>
    ¬ ∃ g : ℕ → Bool, ∀ e ∈ C, ∃ x ∈ e.2, g x = e.1
  have hA : A ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨e, hs, hp, he⟩ := force g
    have hm : e ∈ A := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_univ _, mem_powerset.mpr hs⟩, hp⟩
    obtain ⟨x, hx, h⟩ := hg e hm
    exact he x hx h
  obtain ⟨C, hC, hmin⟩ := exists_min_image S Finset.card ⟨A, hA⟩
  obtain ⟨hs, hb⟩ := mem_filter.mp hC
  have hCA := mem_powerset.mp hs
  have hn : C.Nonempty := by
    by_contra h
    exact hb ⟨fun _ => true, fun e he => False.elim (h ⟨e, he⟩)⟩
  refine ⟨C, hn, fun e he => (mem_filter.mp (hCA he)).2, hb, ?_⟩
  intro D hD
  by_contra h
  have hDS : D ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (hD.1.trans hCA), h⟩
  exact (card_lt_card hD).not_ge (hmin D hDS)

/- If a progression would turn entirely blue after changing one point,
that point lies strictly between the ends. Its two adjacent points
therefore impose a spacing condition on any red progression through it. -/
theorem interior_blocker {c : ℕ → Bool} {n l x a b : ℕ} (hl : 4 ≤ l)
    (hb : 0 < b) (ha : 0 < a) (hnear : ¬ hasProgression c n (l - 1) false)
    (h : ∀ t < l, a + t * b ≤ n ∧ (a + t * b ≠ x → c (a + t * b) = false)) :
    ∃ j, 0 < j ∧ j + 1 < l ∧ a + j * b = x ∧
      c (x - b) = false ∧ c (x + b) = false := by
  have inside : ∃ j, j < l - 1 ∧ a + j * b = x := by
    by_contra! hm
    exact hnear ⟨a, b, ha, hb, fun i hi =>
      ⟨(h i (by omega)).1, (h i (by omega)).2 (hm i hi)⟩⟩
  obtain ⟨j, hj, hjx⟩ := inside
  have hjp : 0 < j := by
    by_contra! hz
    have hax : a = x := by simpa [show j = 0 by omega] using hjx
    apply hnear
    refine ⟨a + b, b, by omega, hb, fun i hi => ?_⟩
    have eq : a + b + i * b = a + (i + 1) * b := by ring
    rw [eq]
    exact ⟨(h (i + 1) (by omega)).1, (h (i + 1) (by omega)).2
      (by have := Nat.mul_pos (Nat.succ_pos i) hb; omega)⟩
  refine ⟨j, hjp, by omega, hjx, ?_, ?_⟩
  · have hleft : a + (j - 1) * b + b = x := by
      rw [add_assoc, ← Nat.succ_mul, show (j - 1).succ = j by omega, hjx]
    rw [show x - b = a + (j - 1) * b by omega]
    exact (h (j - 1) (by omega)).2 (by omega)
  · have hright : a + (j + 1) * b = x + b := by rw [Nat.succ_mul, ← add_assoc, hjx]
    rw [← hright]
    exact (h (j + 1) (by omega)).2 (by omega)

theorem step_separation {c : ℕ → Bool} {s d k i b : ℕ}
    (hi : i < k) (hred : ∀ t < k, c (s + t * d) = true)
    (hleft : c (s + i * d - b) = false) (hright : c (s + i * d + b) = false)
    (hd : d ∣ b) : max (i + 1) (k - i) * d ≤ b := by
  obtain ⟨q, hq⟩ := hd
  rw [Nat.mul_comm d q] at hq
  subst b
  have hq1 : i + 1 ≤ q := by
    by_contra! h
    have heq : s + i * d - q * d = s + (i - q) * d := by
      have hm : q * d ≤ i * d := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.sub_mul]
      omega
    rw [heq, hred _ (by omega)] at hleft
    contradiction
  have hq2 : k - i ≤ q := by
    by_contra! h
    rw [add_assoc, ← Nat.add_mul, hred _ (by omega)] at hright
    contradiction
  exact Nat.mul_le_mul_right _ (max_le hq1 hq2)

/- The finite interval lemma is by ehsanmok, adapting work of jacklarmer. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/opg-concavity-of-van-der-waerden-numbers.R1.H1.lean#L12-L37 (via LTS Wiki)
lemma vdwH1_exists (L : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ color : ℕ → Bool,
    ∃ c : Bool, hasProgression color N L c := by
  classical
  obtain ⟨ι, fi, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin L) Bool
  let := fi
  refine ⟨1 + Fintype.card ι * L, by omega, fun color => ?_⟩
  obtain ⟨line, col, mono⟩ := hj fun v => color (1 + ∑ i, (v i).val)
  let fx : ι → ℕ := fun i => ((line.idxFun i).map Fin.val).getD 0
  let wt : ι → ℕ := fun i => if line.idxFun i = none then 1 else 0
  have hd : 0 < ∑ i, wt i := by
    obtain ⟨i, hi⟩ := line.proper
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp [wt, hi]⟩
  have val (j : Fin L) : 1 + ∑ i, (line j i).val = (1 + ∑ i, fx i) + j.val * ∑ i, wt i := by
    have dig i : (line j i).val = fx i + j.val * wt i := by
      cases h : line.idxFun i <;> simp [Combinatorics.Line.coe_apply, fx, wt, h]
    simp only [dig, Finset.sum_add_distrib, Finset.mul_sum, Nat.add_assoc]
  refine ⟨col, 1 + ∑ i, fx i, ∑ i, wt i, by omega, hd, fun i hi => ?_⟩
  have hv := val ⟨i, hi⟩
  have hm := mono ⟨i, hi⟩
  simp only at hv hm
  rw [← hv]
  refine ⟨?_, hm⟩
  have hle : (∑ i' : ι, (line ⟨i, hi⟩ i').val) ≤ ∑ _i' : ι, L :=
    Finset.sum_le_sum fun i' _ => (line ⟨i, hi⟩ i').isLt.le
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

/- A blue obstruction avoiding the compulsory points must involve
at least two independent choices. This implication uses the original
colouring, before any red points are changed. -/
theorem two_choices {n l a b : ℕ} {c : ℕ → Bool} {D : Finset ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hnear : ¬ hasProgression c n (l - 1) false)
    (hD : ∀ x, x ≤ n → c x = true →
      (∃ u v : ℕ, 0 < u ∧ 0 < v ∧
        ∀ t < l, u + t * v ≤ n ∧ (u + t * v ≠ x → c (u + t * v) = false)) → x ∈ D)
    (hbound : ∀ t < l, a + t * b ≤ n)
    (hfree : ∀ t < l, a + t * b ∉ D) :
    2 ≤ (((range l).image (fun i => a + i * b)).filter (fun x => c x = true)).card := by
  let P := (range l).image (fun i => a + i * b)
  have term (i) (hi : i < l) : a + i * b ∈ P := mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  have red : ∃ i < l, c (a + i * b) = true := by
    by_contra! h
    apply hnear
    refine ⟨a, b, ha, hb, fun i hi => ⟨hbound i (by omega), ?_⟩⟩
    simpa using h i (by omega)
  obtain ⟨i, hi, hred⟩ := red
  by_contra! h
  have unique := card_le_one.mp (Nat.le_of_lt_succ h)
  apply hfree i hi
  apply hD _ (hbound i hi) hred
  refine ⟨a, b, ha, hb, fun t ht => ⟨hbound t ht, fun hne => ?_⟩⟩
  cases he : c (a + t * b) with
  | false => rfl
  | true =>
    exact False.elim (hne (unique _ (mem_filter.mpr ⟨term t ht, he⟩)
      _ (mem_filter.mpr ⟨term i hi, hred⟩)))

theorem endpoint {k l : ℕ} (hlk : l ≤ k) :
    0 < w k l ∧ ∀ g : ℕ → Bool, hasProgression g (w k l) k true ∨
      hasProgression g (w k l) l false := by
  obtain ⟨m, hm, h⟩ := vdwH1_exists k
  apply w_mem hm
  intro g
  obtain ⟨b, s, d, hs, hd, hu⟩ := h g
  cases b
  · exact Or.inr ⟨s, d, hs, hd, fun i hi => hu i (hi.trans_le hlk)⟩
  · exact Or.inl ⟨s, d, hs, hd, hu⟩

/- Multiples of a prime p are blue. A red progression of length k
must have step at least p, while a blue one must also start at p
or later. The construction applies uniformly to every p at most k. -/
theorem prime_bound {k l : ℕ} (hl : 2 ≤ l) (hlk : l ≤ k)
    (p : ℕ) (hp : p.Prime) (hpk : p ≤ k) :
    min ((k - 1) * p + 1) (l * p) ≤ w k l := by
  let _ : Fact p.Prime := ⟨hp⟩
  let g (x : ℕ) := decide (¬ p ∣ x)
  rcases (endpoint hlk).2 g with ⟨s, d, hs, hd, h⟩ | ⟨s, d, hs, hd, h⟩
  · have hpd : p ∣ d := by
      by_contra hnd
      have hd' : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hnd
      let j : ZMod p := -(s : ZMod p) / (d : ZMod p)
      have hj : p ∣ s + j.val * d := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
        exact (congrArg ((s : ZMod p) + ·) (div_mul_cancel₀ (-(s : ZMod p)) hd')).trans
          (add_neg_cancel _)
      exact (of_decide_eq_true (h j.val (j.val_lt.trans_le hpk)).2) hj
    have hm := Nat.mul_le_mul_left (k - 1) (Nat.le_of_dvd hd hpd)
    have hb := (h (k - 1) (by omega)).1
    exact (min_le_left _ _).trans (by omega)
  · have hps : p ∣ s := by simpa [g] using (h 0 (by omega)).2
    have hsd : p ∣ s + d := by simpa [g] using (h 1 (by omega)).2
    have hpd := (Nat.dvd_add_right hps).mp hsd
    have hs' := Nat.le_of_dvd hs hps
    have hm := Nat.mul_le_mul_left (l - 1) (Nat.le_of_dvd hd hpd)
    have hb := (h (l - 1) (by omega)).1
    have heq : (l - 1) * p + p = l * p := by
      rw [← Nat.succ_mul, show (l - 1).succ = l by omega]
    exact (min_le_right _ _).trans (by omega)

/- Maximize the red set among shifted avoiders. Each remaining blue point
has its own almost red progression of length k + 1. -/
theorem saturate {n k l : ℕ} (initial : ℕ → Bool)
    (hr : ¬ hasProgression initial n (k + 1) true)
    (hb : ¬ hasProgression initial n (l - 1) false) :
    ∃ c : ℕ → Bool, ¬ hasProgression c n (k + 1) true ∧
      ¬ hasProgression c n (l - 1) false ∧
      (∀ x, 0 < x → x ≤ n → c x = false →
    ∃ a b j : ℕ, 0 < a ∧ 0 < b ∧ j ≤ k ∧ a + j * b = x ∧
      ∀ t ≤ k, a + t * b ≤ n ∧ (a + t * b ≠ x → c (a + t * b) = true)) := by
  classical
  let blue (g : ℕ → Bool) := (Icc 1 n).filter fun x => g x = false
  have h : ∃ m : ℕ, ∃ g : ℕ → Bool, ¬ hasProgression g n (k + 1) true ∧
      ¬ hasProgression g n (l - 1) false ∧ (blue g).card = m :=
    ⟨_, initial, hr, hb, rfl⟩
  obtain ⟨c, hred, hblue, hsize⟩ := Nat.find_spec h
  refine ⟨c, hred, hblue, fun x hx hxn hcx => ?_⟩
  let g := Function.update c x true
  have old (t) (ht : g t = false) : c t = false := by
    by_cases he : t = x
    · subst t
      exact hcx
    · simpa [g, he] using ht
  have hsub : blue g ⊂ blue c := by
    constructor
    · intro t ht
      obtain ⟨ht, hg⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨ht, old t hg⟩
    · intro hs
      have hx' := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_Icc.mpr ⟨hx, hxn⟩, hcx⟩))).2
      simp [g] at hx'
  have noBlue : ¬ hasProgression g n (l - 1) false := by
    rintro ⟨a, b, ha, hb', hu⟩
    exact hblue ⟨a, b, ha, hb', fun i hi => ⟨(hu i hi).1, old _ (hu i hi).2⟩⟩
  have hforced : hasProgression g n (k + 1) true := by
    by_contra hskip
    have hlt : (blue g).card < Nat.find h := (card_lt_card hsub).trans_eq hsize
    exact Nat.find_min h hlt ⟨g, hskip, noBlue, rfl⟩
  obtain ⟨a, b, ha, hb', hu⟩ := hforced
  have hline (i : ℕ) (hi : i ≤ k) :
      a + i * b ≤ n ∧ (a + i * b ≠ x → c (a + i * b) = true) := by
    obtain ⟨hbnd, hcol⟩ := hu i (by omega)
    exact ⟨hbnd, fun he => by simpa [g, he] using hcol⟩
  have hit : ∃ j ≤ k, a + j * b = x := by
    by_contra! hm
    exact hred ⟨a, b, ha, hb', fun i hi =>
      ⟨(hline i (by omega)).1, (hline i (by omega)).2 (hm i (by omega))⟩⟩
  obtain ⟨j, hj, hax⟩ := hit
  exact ⟨a, b, j, ha, hb', hj, hax, hline⟩

/- First obstruction. Every term of one red progression is a compulsory
red point. Each has a progression with blue neighbours on both sides.
When the witness step is a multiple of the red step, both neighbours
must lie past the ends of the red progression. -/
def H1 : Prop :=
  ∀ k l : ℕ, 4 ≤ l → l ≤ k →
  let n := w k l
  (∀ p : ℕ, p.Prime → p ≤ k → min ((k - 1) * p + 1) (l * p) ≤ n) →
  ∀ c : ℕ → Bool, ¬ hasProgression c n (k + 1) true →
    ¬ hasProgression c n (l - 1) false →
  (∀ x, 0 < x → x ≤ n → c x = false →
    ∃ a b j : ℕ, 0 < a ∧ 0 < b ∧ j ≤ k ∧ a + j * b = x ∧
      ∀ t ≤ k, a + t * b ≤ n ∧ (a + t * b ≠ x → c (a + t * b) = true)) →
  ¬ ∃ s d : ℕ, 0 < s ∧ 0 < d ∧ ∀ i < k,
    let x := s + i * d
    x ≤ n ∧ c x = true ∧
    ∃ a b j : ℕ, 0 < a ∧ 0 < b ∧ 0 < j ∧ j + 1 < l ∧ a + j * b = x ∧
      (d ∣ b → max (i + 1) (k - i) * d ≤ b) ∧
      ∀ t < l, a + t * b ≤ n ∧ (a + t * b ≠ x → c (a + t * b) = false)

/- Second obstruction. D consists of the compulsory red points.
The clauses ask for a change on the free part of a red progression,
or for a red point to survive on a progression disjoint from D.
No latter clause is a singleton. The family has strict expansion
and simultaneous private witnesses in both directions. -/
def H2 : Prop :=
  ∀ k l : ℕ, 4 ≤ l → l ≤ k →
  let n := w k l
  (∀ p : ℕ, p.Prime → p ≤ k → min ((k - 1) * p + 1) (l * p) ≤ n) →
  ∀ c : ℕ → Bool, ¬ hasProgression c n (k + 1) true →
    ¬ hasProgression c n (l - 1) false →
  (∀ x, 0 < x → x ≤ n → c x = false →
    ∃ a b j : ℕ, 0 < a ∧ 0 < b ∧ j ≤ k ∧ a + j * b = x ∧
      ∀ t ≤ k, a + t * b ≤ n ∧ (a + t * b ≠ x → c (a + t * b) = true)) →
  ¬ ∃ (D : Finset ℕ) (C : Finset (Bool × Finset ℕ)),
    (∀ x, x ∈ D ↔ c x = true ∧
      ∃ a b j : ℕ, 0 < a ∧ 0 < b ∧ 0 < j ∧ j + 1 < l ∧ a + j * b = x ∧
        ∀ t < l, a + t * b ≤ n ∧ (a + t * b ≠ x → c (a + t * b) = false)) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → (∀ i < k, a + i * b ≤ n ∧ c (a + i * b) = true) →
      ∃ i < k, a + i * b ∉ D) ∧
    C.Nonempty ∧
    (∀ e ∈ C, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      let P := (range (if e.1 then l else k)).image (fun i => a + i * b)
      (∀ x ∈ P, x ≤ n) ∧
      ((e.1 = false ∧ (∀ x ∈ P, c x = true) ∧ e.2 = P \ D ∧ e.2.Nonempty) ∨
       (e.1 = true ∧ Disjoint P D ∧ e.2 = P.filter (fun x => c x = true) ∧ 2 ≤ e.2.card))) ∧
    (∀ X : Finset ℕ, X.Nonempty → X ⊆ C.biUnion Prod.snd →
      X.card < (C.filter fun e => (e.2 ∩ X).Nonempty).card) ∧
    ∀ e ∈ C, ∃ g : ℕ → Bool, (∀ x ∈ e.2, g x ≠ e.1) ∧
      (∀ d ∈ C, d ≠ e → ∃ y ∈ d.2, g y = d.1) ∧
      ∀ x ∈ e.2, ∃ f ∈ C, f.1 ≠ e.1 ∧ f.2 ∩ e.2 = {x} ∧
        ∀ y ∈ f.2, y ≠ x → g y = e.1

theorem main : H1 → H2 → OMA.R_opg_concavity_of_van_der_waerden_numbers_R1.H2 := by
  classical
  intro h1 h2 k l hl hlk
  let n := w k l
  obtain ⟨hn, force⟩ := endpoint hlk
  have lower := prime_bound (show 2 ≤ l by omega) hlk
  apply w_le hn
  intro initial
  by_contra! h
  obtain ⟨c, hred, hblue, hsat⟩ := saturate initial h.1 h.2
  let blocker (x : ℕ) := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    ∀ t < l, a + t * b ≤ n ∧ (a + t * b ≠ x → c (a + t * b) = false)
  let D := (range (n + 1)).filter fun x => c x = true ∧ blocker x
  have mark (x) (hx : x ≤ n) (hc : c x = true) (hh : blocker x) : x ∈ D :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hc, hh⟩
  have free (s d : ℕ) (hs : 0 < s) (hd : 0 < d)
      (h : ∀ i < k, s + i * d ≤ n ∧ c (s + i * d) = true) :
      ∃ i < k, s + i * d ∉ D := by
    by_contra! he
    apply h1 k l hl hlk lower c hred hblue hsat
    refine ⟨s, d, hs, hd, fun i hi => ?_⟩
    obtain ⟨a, b, ha, hb, hw⟩ := (mem_filter.mp (he i hi)).2.2
    obtain ⟨j, hj, hj', hx, hleft, hright⟩ := interior_blocker hl hb ha hblue hw
    exact ⟨(h i hi).1, (h i hi).2, a, b, j, ha, hb, hj, hj', hx,
      step_separation hi (fun t ht => (h t ht).2) hleft hright, hw⟩
  let p (e : Bool × Finset ℕ) : Prop :=
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      let P := (range (if e.1 then l else k)).image (fun i => a + i * b)
      (∀ x ∈ P, x ≤ n) ∧
      ((e.1 = false ∧ (∀ x ∈ P, c x = true) ∧ e.2 = P \ D ∧ e.2.Nonempty) ∨
       (e.1 = true ∧ Disjoint P D ∧ e.2 = P.filter (fun x => c x = true) ∧ 2 ≤ e.2.card))
  have rp : ∀ g : ℕ → Bool, ∃ e : Bool × Finset ℕ,
      e.2 ⊆ range (n + 1) ∧ p e ∧ ∀ x ∈ e.2, g x ≠ e.1 := by
    intro g
    let G (x : ℕ) := if x ∈ D then true else if c x then g x else false
    rcases force G with ⟨s, d, hs, hd, h⟩ | ⟨s, d, hs, hd, h⟩
    · let P := (range k).image fun i => s + i * d
      have hp (x) (hx : x ∈ P) : x ≤ n ∧ G x = true := by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact h i (mem_range.mp hi)
      have hc (x) (hx : x ∈ P) : c x = true := by
        by_cases hm : x ∈ D
        · exact (mem_filter.mp hm).2.1
        · exact (show c x = true ∧ g x = true by simpa [G, hm] using (hp x hx).2).1
      obtain ⟨i, hi, hfree⟩ := free s d hs hd fun i hi =>
        ⟨(h i hi).1, hc _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)⟩
      have hne : (P \ D).Nonempty :=
        ⟨_, mem_sdiff.mpr ⟨mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩, hfree⟩⟩
      refine ⟨(false, P \ D), ?_, ⟨s, d, hs, hd, fun x hx => (hp x hx).1,
        Or.inl ⟨rfl, hc, rfl, hne⟩⟩, ?_⟩
      · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hp x (mem_sdiff.mp hx).1).1)
      · intro x hx
        obtain ⟨hxP, hxD⟩ := mem_sdiff.mp hx
        simpa [G, hxD, hc x hxP] using (hp x hxP).2
    · let P := (range l).image fun i => s + i * d
      have hp (x) (hx : x ∈ P) : x ≤ n ∧ G x = false := by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact h i (mem_range.mp hi)
      have disj : Disjoint P D := Finset.disjoint_left.mpr fun x hx hd' => by
        simpa [G, hd'] using (hp x hx).2
      have size := two_choices hs hd hblue mark (fun i hi => (h i hi).1)
        (fun i hi => Finset.disjoint_left.mp disj (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩))
      refine ⟨(true, P.filter fun x => c x = true), ?_, ⟨s, d, hs, hd,
        fun x hx => (hp x hx).1, Or.inr ⟨rfl, disj, rfl, size⟩⟩, ?_⟩
      · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hp x (mem_filter.mp hx).1).1)
      · intro x hx
        obtain ⟨hxP, hcx⟩ := mem_filter.mp hx
        simpa [G, Finset.disjoint_left.mp disj hxP, hcx] using (hp x hxP).2
  obtain ⟨C, hne, hp, bad, minimal⟩ := core_exists _ _ rp
  apply h2 k l hl hlk lower c hred hblue hsat
  refine ⟨D, C, ?_, free, hne, hp, strict_expansion bad minimal, private_neighbours bad minimal⟩
  intro x
  constructor
  · intro hx
    obtain ⟨_, hc, a, b, ha, hb, h⟩ := mem_filter.mp hx
    obtain ⟨j, hj, hj', hax, _⟩ := interior_blocker hl hb ha hblue h
    exact ⟨hc, a, b, j, ha, hb, hj, hj', hax, h⟩
  · rintro ⟨hc, a, b, j, ha, hb, hj, hj', hax, h⟩
    exact mark x (hax ▸ (h j (by omega)).1) hc ⟨a, b, ha, hb, h⟩

end OMA.R_opg_concavity_of_van_der_waerden_numbers_R1_H2_R2
