import OMAStatements.S_mo_397528_c2

open OMA.S_mo_397528_c2

/-!
# Proof of `OMA.S_mo_397528_c2.main`

Proves all four parts:
1. Coordinate-sum Frobenius bound and finiteness for `Fin d → ℕ` (and, as a lemma for part 4, the parent's `ℕ` case).
2. General finitely generated graded-monoid Frobenius bound, finiteness, and binomial cardinality bound.
3. Word-length properties, Frobenius bound, finiteness for `PosBraid n` (`n ≥ 2`), and exact counts
   for `PosBraid 3` at `g = 0` and `g = 1`.
4. Non-Archimedean left-ordered cone absorption, bijection with genus-`g` submonoids of `ℕ`,
   finiteness, and concrete non-finitely-generated instantiation on `heisPosCone` in `Heis3`.
-/

namespace OMA.P_mo_397528_c2

/-! ### Part 2: General finitely generated graded-monoid theorem -/

private lemma list_len_prod {M : Type*} [Monoid M] (len : M → ℕ)
    (h1 : len 1 = 0) (hmul : ∀ x y : M, len (x * y) = len x + len y) :
    ∀ l : List M, (∀ a ∈ l, len a = 1) → len l.prod = l.length
  | [], _ => by simp [h1]
  | a :: t, h => by
      have ha : len a = 1 := h a (by simp)
      have ht : len t.prod = t.length := list_len_prod len h1 hmul t (fun b hb => h b (by simp [hb]))
      rw [List.prod_cons, hmul, ha, ht, List.length_cons]
      omega

private lemma exists_list_len_one {M : Type*} [Monoid M] (len : M → ℕ)
    (hgen : Submonoid.closure {a : M | len a = 1} = ⊤) (x : M) :
    ∃ l : List M, (∀ a ∈ l, len a = 1) ∧ l.prod = x := by
  have hx : x ∈ Submonoid.closure {a : M | len a = 1} := by
    rw [hgen]
    trivial
  induction hx using Submonoid.closure_induction with
  | mem a ha =>
      exact ⟨[a], by simpa using ha, by simp⟩
  | one =>
      exact ⟨[], by simp, by simp⟩
  | mul y z _ _ ihy ihz =>
      rcases ihy with ⟨ly, hly, rfl⟩
      rcases ihz with ⟨lz, hlz, rfl⟩
      refine ⟨ly ++ lz, ?_, by simp⟩
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hly a h
      · exact hlz a h

private lemma graded_frobenius_bound {M : Type*} [Monoid M] (len : M → ℕ)
    (h1 : len 1 = 0)
    (hmul : ∀ x y : M, len (x * y) = len x + len y)
    (h0 : ∀ x : M, len x = 0 → x = 1)
    (hgen : Submonoid.closure {a : M | len a = 1} = ⊤)
    (g : ℕ) (S : Submonoid M) (hcard : ((S : Set M)ᶜ).encard = g)
    (x : M) (hx : x ∉ S) :
    len x ≤ 2 * g - 1 := by
  classical
  have hfin : ((S : Set M)ᶜ).Finite :=
    Set.encard_ne_top_iff.mp (by rw [hcard]; exact ENat.natCast_ne_top g)
  set G : Finset M := hfin.toFinset
  have hGcard : G.card = g := by
    have hcast : (G.card : ℕ∞) = g := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hcard]
    exact Nat.cast_injective hcast
  have hxG : x ∈ G := hfin.mem_toFinset.mpr hx
  have hg1 : 1 ≤ g := by
    rw [← hGcard]
    exact Finset.one_le_card.mpr ⟨x, hxG⟩
  set G' : Finset M := G.erase x
  have hG'card : G'.card = g - 1 := by
    rw [Finset.card_erase_of_mem hxG, hGcard]
  have hL1 : 1 ≤ len x := by
    by_contra h
    exact hx (h0 x (by omega) ▸ S.one_mem)
  obtain ⟨l, hl, hprod⟩ := exists_list_len_one len hgen x
  have hllen : l.length = len x := by
    rw [← hprod, list_len_prod len h1 hmul l hl]
  let u : ℕ → M := fun k => (l.take k).prod
  let v : ℕ → M := fun k => (l.drop k).prod
  have hu_len : ∀ k ∈ Finset.Ico 1 (len x), len (u k) = k := by
    intro k hk
    have hklt : k < len x := (Finset.mem_Ico.mp hk).2
    have htk : ∀ a ∈ l.take k, len a = 1 := fun a ha => hl a (List.mem_of_mem_take ha)
    rw [list_len_prod len h1 hmul (l.take k) htk, List.length_take, hllen]
    omega
  have hv_len : ∀ k ∈ Finset.Ico 1 (len x), len (v k) = len x - k := by
    intro k _
    have hdk : ∀ a ∈ l.drop k, len a = 1 := fun a ha => hl a (List.mem_of_mem_drop ha)
    rw [list_len_prod len h1 hmul (l.drop k) hdk, List.length_drop, hllen]
  have huv : ∀ k, u k * v k = x := by
    intro k
    change (l.take k).prod * (l.drop k).prod = x
    rw [← List.prod_append, List.take_append_drop, hprod]
  let A : Finset ℕ := (Finset.Ico 1 (len x)).filter (fun k => u k ∉ S)
  let B : Finset ℕ := (Finset.Ico 1 (len x)).filter (fun k => v k ∉ S)
  have hsub : Finset.Ico 1 (len x) ⊆ A ∪ B := by
    intro k hk
    rw [Finset.mem_union]
    by_cases huS : u k ∈ S
    · right
      refine Finset.mem_filter.mpr ⟨hk, ?_⟩
      intro hvS
      exact hx (huv k ▸ S.mul_mem huS hvS)
    · left
      exact Finset.mem_filter.mpr ⟨hk, huS⟩
  have hsum : len x - 1 ≤ A.card + B.card := by
    calc
      len x - 1 = (Finset.Ico 1 (len x)).card := by simp
      _ ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
  have hA : A.card ≤ G'.card := by
    refine Finset.card_le_card_of_injOn u ?_ ?_
    · intro k hk
      have hkI : k ∈ Finset.Ico 1 (len x) := (Finset.mem_filter.mp hk).1
      have hku : u k ∉ S := (Finset.mem_filter.mp hk).2
      have hklt : k < len x := (Finset.mem_Ico.mp hkI).2
      have hne : u k ≠ x := by
        intro hEq
        have hlen := hu_len k hkI
        rw [hEq] at hlen
        omega
      exact Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr hku⟩
    · intro k1 hk1 k2 hk2 hEq
      have hk1I : k1 ∈ Finset.Ico 1 (len x) := (Finset.mem_filter.mp hk1).1
      have hk2I : k2 ∈ Finset.Ico 1 (len x) := (Finset.mem_filter.mp hk2).1
      have h1' := hu_len k1 hk1I
      have h2' := hu_len k2 hk2I
      rw [hEq] at h1'
      omega
  have hB : B.card ≤ G'.card := by
    refine Finset.card_le_card_of_injOn v ?_ ?_
    · intro k hk
      have hkI : k ∈ Finset.Ico 1 (len x) := (Finset.mem_filter.mp hk).1
      have hkv : v k ∉ S := (Finset.mem_filter.mp hk).2
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hkI).1
      have hne : v k ≠ x := by
        intro hEq
        have hlen := hv_len k hkI
        rw [hEq] at hlen
        omega
      exact Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr hkv⟩
    · intro k1 hk1 k2 hk2 hEq
      have hk1I : k1 ∈ Finset.Ico 1 (len x) := (Finset.mem_filter.mp hk1).1
      have hk2I : k2 ∈ Finset.Ico 1 (len x) := (Finset.mem_filter.mp hk2).1
      have hk1lt : k1 < len x := (Finset.mem_Ico.mp hk1I).2
      have hk2lt : k2 < len x := (Finset.mem_Ico.mp hk2I).2
      have h1' := hv_len k1 hk1I
      have h2' := hv_len k2 hk2I
      rw [hEq] at h1'
      omega
  omega

private lemma graded_finite_and_ncard {M : Type*} [Monoid M] (len : M → ℕ)
    (h1 : len 1 = 0)
    (hmul : ∀ x y : M, len (x * y) = len x + len y)
    (h0 : ∀ x : M, len x = 0 → x = 1)
    (hgen : Submonoid.closure {a : M | len a = 1} = ⊤)
    (hfin : ∀ k : ℕ, {x : M | len x = k}.Finite)
    (g : ℕ) :
    {S : Submonoid M | ((S : Set M)ᶜ).encard = g}.Finite ∧
    {S : Submonoid M | ((S : Set M)ᶜ).encard = g}.ncard ≤
      Nat.choose ({x : M | 1 ≤ len x ∧ len x ≤ 2 * g - 1}.ncard) g := by
  classical
  let B : Set M := {x : M | 1 ≤ len x ∧ len x ≤ 2 * g - 1}
  have hBfin : B.Finite := by
    have hU : (⋃ k ∈ (Finset.Icc 1 (2 * g - 1) : Set ℕ), {x : M | len x = k}).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet (Finset.Icc 1 (2 * g - 1))) (fun k _ => hfin k)
    refine hU.subset ?_
    intro x hx
    exact Set.mem_biUnion (Finset.mem_Icc.mpr hx) rfl
  let Bf : Finset M := hBfin.toFinset
  let Cg : Set (Submonoid M) := {S : Submonoid M | ((S : Set M)ᶜ).encard = g}
  let f : Submonoid M → Finset M := fun S => Bf.filter (fun x => x ∉ S)
  have hcoe : ∀ S ∈ Cg, (f S : Set M) = (S : Set M)ᶜ := by
    intro S hS
    ext x
    simp only [f, Finset.coe_filter, Set.mem_ofPred_eq, Bf, Set.Finite.mem_toFinset,
      Set.mem_compl_iff, SetLike.mem_coe, and_iff_right_iff_imp]
    intro hx
    have hle : len x ≤ 2 * g - 1 := graded_frobenius_bound len h1 hmul h0 hgen g S hS x hx
    have hge : 1 ≤ len x := by
      by_contra h
      exact hx (h0 x (by omega) ▸ S.one_mem)
    exact ⟨hge, hle⟩
  have hmaps : Set.MapsTo f Cg (Bf.powersetCard g : Set (Finset M)) := by
    intro S hS
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ Bf, ?_⟩
    have hcast : ((f S).card : ℕ∞) = g := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hcoe S hS]
      exact hS
    exact Nat.cast_injective hcast
  have hinj : Set.InjOn f Cg := by
    intro S1 hS1 S2 hS2 hEq
    have hcompl : (S1 : Set M)ᶜ = (S2 : Set M)ᶜ := by
      rw [← hcoe S1 hS1, ← hcoe S2 hS2, hEq]
    exact SetLike.coe_injective (compl_injective hcompl)
  have hPfin : (Bf.powersetCard g : Set (Finset M)).Finite := Finset.finite_toSet _
  have hCg_fin : Cg.Finite :=
    Set.Finite.of_finite_image (hPfin.subset hmaps.image_subset) hinj
  have hncard : Cg.ncard ≤ Nat.choose B.ncard g := by
    calc
      Cg.ncard ≤ (Bf.powersetCard g : Set (Finset M)).ncard :=
        Set.ncard_le_ncard_of_injOn f hmaps hinj hPfin
      _ = (Bf.powersetCard g).card := Set.ncard_coe_finset _
      _ = Nat.choose Bf.card g := Finset.card_powersetCard g Bf
      _ = Nat.choose B.ncard g := by rw [Set.ncard_eq_toFinset_card B hBfin]
  exact ⟨hCg_fin, hncard⟩

private lemma clause2_main :
    ∀ (M : Type*) [Monoid M] (len : M → ℕ),
      (len 1 = 0) →
      (∀ x y : M, len (x * y) = len x + len y) →
      (∀ x : M, len x = 0 → x = 1) →
      (Submonoid.closure {a : M | len a = 1} = ⊤) →
      (∀ k : ℕ, {x : M | len x = k}.Finite) →
      ∀ g : ℕ,
        (∀ S : Submonoid M, ((S : Set M)ᶜ).encard = g →
          ∀ x : M, x ∉ S → len x ≤ 2 * g - 1) ∧
        {S : Submonoid M | ((S : Set M)ᶜ).encard = g}.Finite ∧
        {S : Submonoid M | ((S : Set M)ᶜ).encard = g}.ncard ≤
          Nat.choose ({x : M | 1 ≤ len x ∧ len x ≤ 2 * g - 1}.ncard) g := by
  intro M _ len h1 hmul h0 hgen hfin g
  have hfn := graded_finite_and_ncard len h1 hmul h0 hgen hfin g
  exact ⟨fun S hS x hx => graded_frobenius_bound len h1 hmul h0 hgen g S hS x hx, hfn.1, hfn.2⟩

/-! ### Part 1: `ℕ` and `Fin d → ℕ` -/

private lemma addSubmonoid_encard_toSubmonoid {A : Type*} [AddMonoid A] (S : AddSubmonoid A) :
    ((S.toSubmonoid : Set (Multiplicative A))ᶜ).encard = ((S : Set A)ᶜ).encard := by
  have hImg : Multiplicative.ofAdd '' ((S : Set A)ᶜ) = (S.toSubmonoid : Set (Multiplicative A))ᶜ := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hx
      refine ⟨Multiplicative.toAdd x, ?_, rfl⟩
      simpa using hx
  rw [← hImg]
  exact Multiplicative.ofAdd.injective.injOn.encard_image

private lemma clause1_fin_pow (d g : ℕ) :
    (∀ S : AddSubmonoid (Fin d → ℕ), ((S : Set (Fin d → ℕ))ᶜ).encard = g →
      ∀ x : Fin d → ℕ, x ∉ S → ∑ i : Fin d, x i ≤ 2 * g - 1) ∧
    {S : AddSubmonoid (Fin d → ℕ) | ((S : Set (Fin d → ℕ))ᶜ).encard = g}.Finite := by
  let len : Multiplicative (Fin d → ℕ) → ℕ := fun x => ∑ i : Fin d, Multiplicative.toAdd x i
  have h1 : len 1 = 0 := by simp [len]
  have hmul : ∀ x y : Multiplicative (Fin d → ℕ), len (x * y) = len x + len y := by
    intro x y
    simp [len, Finset.sum_add_distrib]
  have h0 : ∀ x : Multiplicative (Fin d → ℕ), len x = 0 → x = 1 := by
    intro x hx
    apply Multiplicative.toAdd.injective
    ext i
    have hsum0 : ∀ j ∈ (Finset.univ : Finset (Fin d)), Multiplicative.toAdd x j = 0 :=
      Finset.sum_eq_zero_iff.mp hx
    simpa using hsum0 i (Finset.mem_univ i)
  have hgen : Submonoid.closure {a : Multiplicative (Fin d → ℕ) | len a = 1} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let f : Fin d → ℕ := Multiplicative.toAdd x
    have hf : f = ∑ i : Fin d, f i • Pi.single i (1 : ℕ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hxEq : x = ∏ i : Fin d, (Multiplicative.ofAdd (Pi.single i (1 : ℕ))) ^ (f i) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      simpa [f] using hf
    rw [hxEq]
    refine Submonoid.prod_mem _ ?_
    intro i _
    refine Submonoid.pow_mem _ ?_ _
    refine Submonoid.subset_closure ?_
    change ∑ j : Fin d, Pi.single i (1 : ℕ) j = 1
    simp [Pi.single_apply]
  have hfin : ∀ k : ℕ, {x : Multiplicative (Fin d → ℕ) | len x = k}.Finite := by
    intro k
    have hpi : (Set.pi (Set.univ : Set (Fin d)) (fun _ : Fin d => Set.Iic k)).Finite :=
      Set.Finite.pi (fun _ => Set.finite_Iic k)
    have hpre : (Multiplicative.toAdd ⁻¹'
        Set.pi (Set.univ : Set (Fin d)) (fun _ : Fin d => Set.Iic k)).Finite :=
      hpi.preimage Multiplicative.toAdd.injective.injOn
    refine hpre.subset ?_
    intro x hx i _
    have hle : Multiplicative.toAdd x i ≤ ∑ j : Fin d, Multiplicative.toAdd x j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hx ▸ hle
  have hres := clause2_main (Multiplicative (Fin d → ℕ)) len h1 hmul h0 hgen hfin g
  refine ⟨?_, ?_⟩
  · intro S hS x hx
    have hS' : ((S.toSubmonoid : Set (Multiplicative (Fin d → ℕ)))ᶜ).encard = g := by
      rw [addSubmonoid_encard_toSubmonoid, hS]
    have hx' : Multiplicative.ofAdd x ∉ S.toSubmonoid := hx
    simpa [len] using hres.1 S.toSubmonoid hS' (Multiplicative.ofAdd x) hx'
  · refine Set.Finite.of_finite_image (f := AddSubmonoid.toSubmonoid) ?_
      AddSubmonoid.toSubmonoid.injective.injOn
    refine hres.2.1.subset ?_
    rintro _ ⟨S, hS, rfl⟩
    change ((S.toSubmonoid : Set (Multiplicative (Fin d → ℕ)))ᶜ).encard = g
    rw [addSubmonoid_encard_toSubmonoid]
    exact hS

/-- The parent's theorem (proved on main by yhay81, PR 154169), not claimed here: used by part 4. -/
private lemma clause1_nat (g : ℕ) :
    {S : AddSubmonoid ℕ | ((S : Set ℕ)ᶜ).encard = g}.Finite := by
  let len : Multiplicative ℕ → ℕ := Multiplicative.toAdd
  have h1 : len 1 = 0 := by simp [len]
  have hmul : ∀ x y : Multiplicative ℕ, len (x * y) = len x + len y := by
    intro x y; simp [len]
  have h0 : ∀ x : Multiplicative ℕ, len x = 0 → x = 1 := by
    intro x hx
    apply Multiplicative.toAdd.injective
    simpa [len] using hx
  have hgen : Submonoid.closure {a : Multiplicative ℕ | len a = 1} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxEq : x = (Multiplicative.ofAdd (1 : ℕ)) ^ (Multiplicative.toAdd x) := by
      apply Multiplicative.toAdd.injective
      simp
    rw [hxEq]
    exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp [len])) _
  have hfin : ∀ k : ℕ, {x : Multiplicative ℕ | len x = k}.Finite := by
    intro k
    have hsub : {x : Multiplicative ℕ | len x = k} ⊆ {Multiplicative.ofAdd k} := by
      intro x hx
      simp only [Set.mem_singleton_iff]
      apply Multiplicative.toAdd.injective
      simpa [len] using hx
    exact (Set.finite_singleton _).subset hsub
  have hres := clause2_main (Multiplicative ℕ) len h1 hmul h0 hgen hfin g
  refine Set.Finite.of_finite_image (f := AddSubmonoid.toSubmonoid) ?_
    AddSubmonoid.toSubmonoid.injective.injOn
  refine hres.2.1.subset ?_
  rintro _ ⟨S, hS, rfl⟩
  change ((S.toSubmonoid : Set (Multiplicative ℕ))ᶜ).encard = g
  rw [addSubmonoid_encard_toSubmonoid]
  exact hS

/-! ### Part 3: Artin positive braid monoid `PosBraid n` and `PosBraid 3` counts -/

private lemma braidLen_one (n : ℕ) : braidLen (1 : PosBraid n) = 0 := rfl

private lemma braidLen_mul (n : ℕ) (x y : PosBraid n) :
    braidLen (x * y) = braidLen x + braidLen y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  exact List.length_append

private lemma braidLen_eq_zero_iff (n : ℕ) (x : PosBraid n) :
    braidLen x = 0 ↔ x = 1 := by
  refine Quotient.inductionOn x (fun a => ?_)
  constructor
  · intro h
    have ha : a = [] := List.length_eq_zero_iff.mp h
    rw [ha]
    rfl
  · intro h
    have hlen := congrArg braidLen h
    exact hlen

private lemma braidLen_artinGen (n : ℕ) (i : Fin (n - 1)) :
    braidLen (artinGen i : PosBraid n) = 1 := rfl

private lemma posBraid_closure_len_one (n : ℕ) :
    Submonoid.closure {a : PosBraid n | braidLen a = 1} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Quotient.inductionOn x (fun l => ?_)
  induction l with
  | nil => exact Submonoid.one_mem _
  | cons i t ih =>
      let qt : PosBraid n := Quotient.mk (braidSetoid (n - 1)) t
      have hcons : (Quotient.mk (braidSetoid (n - 1)) (i :: t) : PosBraid n) =
          artinGen i * qt := rfl
      rw [hcons]
      exact Submonoid.mul_mem _ (Submonoid.subset_closure (braidLen_artinGen n i)) ih

private lemma posBraid_finite_graded (n k : ℕ) :
    {x : PosBraid n | braidLen x = k}.Finite := by
  let g : (Fin k → Fin (n - 1)) → PosBraid n :=
    fun f => Quotient.mk (braidSetoid (n - 1)) (List.ofFn f)
  refine (Set.finite_range g).subset ?_
  intro x hx
  refine Quotient.inductionOn x (fun l hl => ?_) hx
  have hlen : l.length = k := hl
  refine ⟨fun i => l.get (i.cast hlen.symm), ?_⟩
  change Quotient.mk (braidSetoid (n - 1)) (List.ofFn (fun i => l.get (i.cast hlen.symm))) =
    Quotient.mk (braidSetoid (n - 1)) l
  congr 1
  apply List.ext_get
  · simp [hlen]
  · intro m hm1 hm2
    simp

private lemma braidEquiv_length_eq {m : ℕ} {u v : List (Fin m)} (h : braidEquiv m u v) :
    u.length = v.length := by
  induction h with
  | rel x y hxy => cases hxy <;> simp
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma braidEquiv_eq_of_length_lt_two {m : ℕ} {u v : List (Fin m)}
    (h : braidEquiv m u v) : u.length < 2 → u = v := by
  induction h with
  | rel x y hxy =>
      intro hlt
      cases hxy with
      | braid i h =>
          simp only [List.length_append, List.length_cons, List.length_nil] at hlt
          omega
      | comm i j h =>
          simp only [List.length_append, List.length_cons, List.length_nil] at hlt
          omega
  | refl _ => intro _; rfl
  | symm x y hxy ih =>
      intro hlt
      have hlen : x.length = y.length := braidEquiv_length_eq hxy
      exact (ih (by omega)).symm
  | trans x y z hxy _ ih1 ih2 =>
      intro hlt
      have h1 : x = y := ih1 hlt
      subst h1
      exact ih2 hlt

private lemma posBraid3_gen0_ne_gen1 :
    (artinGen (0 : Fin 2) : PosBraid 3) ≠ artinGen (1 : Fin 2) := by
  intro hEq
  have heq : braidEquiv 2 [(0 : Fin 2)] [(1 : Fin 2)] := Quotient.exact hEq
  have hlist : [(0 : Fin 2)] = [(1 : Fin 2)] :=
    braidEquiv_eq_of_length_lt_two heq (by simp)
  have h01 : (0 : Fin 2) = (1 : Fin 2) := by
    injection hlist
  exact absurd h01 (by decide)

private lemma posBraid3_len_one_cases (x : PosBraid 3) (hx : braidLen x = 1) :
    x = artinGen (0 : Fin 2) ∨ x = artinGen (1 : Fin 2) := by
  refine Quotient.inductionOn x (fun l hl => ?_) hx
  cases l with
  | nil => simp [braidLen] at hl
  | cons a t =>
      cases t with
      | nil =>
          fin_cases a
          · left; rfl
          · right; rfl
      | cons b t' =>
          simp [braidLen] at hl

private def posBraid3Miss (i : Fin 2) : Submonoid (PosBraid 3) where
  carrier := {x : PosBraid 3 | x ≠ artinGen i}
  one_mem' := by
    intro hEq
    have hlen := congrArg braidLen hEq
    rw [braidLen_one, braidLen_artinGen] at hlen
    omega
  mul_mem' := by
    intro x y hx hy hxy
    have hsum : braidLen x + braidLen y = 1 := by
      rw [← braidLen_mul 3 x y, hxy, braidLen_artinGen 3 i]
    have hcases : braidLen x = 0 ∨ braidLen y = 0 := by omega
    rcases hcases with hx0 | hy0
    · have hx1 : x = 1 := (braidLen_eq_zero_iff 3 x).mp hx0
      rw [hx1, one_mul] at hxy
      exact hy hxy
    · have hy1 : y = 1 := (braidLen_eq_zero_iff 3 y).mp hy0
      rw [hy1, mul_one] at hxy
      exact hx hxy

private lemma posBraid3_genus0_ncard :
    {S : Submonoid (PosBraid 3) | ((S : Set (PosBraid 3))ᶜ).encard = 0}.ncard = 1 := by
  have hset : {S : Submonoid (PosBraid 3) | ((S : Set (PosBraid 3))ᶜ).encard = 0} = {⊤} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.encard_eq_zero, Set.compl_empty_iff]
    constructor
    · intro h
      exact SetLike.coe_injective h
    · intro h
      rw [h]
      rfl
  rw [hset, Set.ncard_singleton]

private lemma posBraid3_genus1_ncard :
    {S : Submonoid (PosBraid 3) | ((S : Set (PosBraid 3))ᶜ).encard = 1}.ncard = 2 := by
  have hcompl : ∀ i : Fin 2, ((posBraid3Miss i : Set (PosBraid 3))ᶜ) = {artinGen i} := by
    intro i
    ext x
    simp [posBraid3Miss]
  have hmem : ∀ i : Fin 2,
      ((posBraid3Miss i : Set (PosBraid 3))ᶜ).encard = 1 := by
    intro i
    rw [hcompl i, Set.encard_singleton]
  have hne : posBraid3Miss (0 : Fin 2) ≠ posBraid3Miss (1 : Fin 2) := by
    intro hEq
    have h0in : artinGen (0 : Fin 2) ∈ posBraid3Miss (1 : Fin 2) := posBraid3_gen0_ne_gen1
    rw [← hEq] at h0in
    exact h0in rfl
  have hset : {S : Submonoid (PosBraid 3) | ((S : Set (PosBraid 3))ᶜ).encard = 1} =
      {posBraid3Miss (0 : Fin 2), posBraid3Miss (1 : Fin 2)} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hS
      obtain ⟨x, hxEq⟩ := Set.encard_eq_one.mp hS
      have hxnot : x ∉ S := by
        have : x ∈ (S : Set (PosBraid 3))ᶜ := by rw [hxEq]; exact Set.mem_singleton x
        exact this
      have hle : braidLen x ≤ 2 * 1 - 1 :=
        graded_frobenius_bound braidLen (braidLen_one 3) (braidLen_mul 3)
          (fun y hy => (braidLen_eq_zero_iff 3 y).mp hy)
          (posBraid_closure_len_one 3) 1 S hS x hxnot
      have hne0 : braidLen x ≠ 0 := by
        intro h0
        exact hxnot ((braidLen_eq_zero_iff 3 x).mp h0 ▸ S.one_mem)
      have hlen1 : braidLen x = 1 := by omega
      rcases posBraid3_len_one_cases x hlen1 with rfl | rfl
      · left
        apply SetLike.coe_injective
        apply compl_injective
        rw [hxEq, hcompl 0]
      · right
        apply SetLike.coe_injective
        apply compl_injective
        rw [hxEq, hcompl 1]
    · rintro (rfl | rfl)
      · exact hmem 0
      · exact hmem 1
  rw [hset, Set.ncard_pair hne]

private lemma clause3_main :
    ((∀ (n : ℕ), 2 ≤ n →
        (∀ x y : PosBraid n, braidLen (x * y) = braidLen x + braidLen y) ∧
        (∀ x : PosBraid n, braidLen x = 0 ↔ x = 1) ∧
        (∀ k : ℕ, {x : PosBraid n | braidLen x = k}.Finite) ∧
        (∀ g : ℕ,
          (∀ S : Submonoid (PosBraid n), ((S : Set (PosBraid n))ᶜ).encard = g →
            ∀ x : PosBraid n, x ∉ S → braidLen x ≤ 2 * g - 1) ∧
          {S : Submonoid (PosBraid n) | ((S : Set (PosBraid n))ᶜ).encard = g}.Finite)) ∧
      ({S : Submonoid (PosBraid 3) | ((S : Set (PosBraid 3))ᶜ).encard = 0}.ncard = 1) ∧
      ({S : Submonoid (PosBraid 3) | ((S : Set (PosBraid 3))ᶜ).encard = 1}.ncard = 2)) := by
  refine ⟨?_, posBraid3_genus0_ncard, posBraid3_genus1_ncard⟩
  intro n _
  refine ⟨braidLen_mul n, braidLen_eq_zero_iff n, posBraid_finite_graded n, ?_⟩
  intro g
  have hres := clause2_main (PosBraid n) braidLen (braidLen_one n) (braidLen_mul n)
    (fun x hx => (braidLen_eq_zero_iff n x).mp hx) (posBraid_closure_len_one n)
    (posBraid_finite_graded n) g
  exact ⟨hres.1, hres.2.1⟩

/-! ### Part 4: Non-Archimedean left-ordered cone bijection and `Heis3` refutation -/

private lemma pow_injective_of_pos {G : Type*} [Group G] (c : G)
    (hpow : ∀ k : ℕ, c ^ k ≠ 1 ↔ 0 < k) :
    Function.Injective (fun k : ℕ => c ^ k) := by
  intro a b hab
  have hle : ∀ u v : ℕ, u ≤ v → c ^ u = c ^ v → u = v := by
    intro u v huv heq
    have hmul : c ^ u * 1 = c ^ u * c ^ (v - u) := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le huv, heq]
    have h1 : c ^ (v - u) = 1 := (mul_left_cancel hmul).symm
    have hnot : ¬ 0 < v - u := by
      intro hpos
      exact ((hpow (v - u)).mpr hpos) h1
    omega
  rcases le_total a b with h | h
  · exact hle a b h hab
  · exact (hle b a h hab.symm).symm

private lemma cone_absorption {G : Type*} [Group G] (P : Submonoid G) (c : G)
    (hc : c ∈ P)
    (hpow : ∀ k : ℕ, c ^ k ≠ 1 ↔ 0 < k)
    (harch : ∀ x : G, x ∈ P → (∀ k : ℕ, x ≠ c ^ k) →
      (∀ k : ℕ, x * (c ^ k)⁻¹ ∈ P) ∧
      (∀ y : G, y ∈ P → ∀ k : ℕ, x * y ≠ c ^ k ∧ y * x ≠ c ^ k))
    (g : ℕ) (S : Submonoid P) (hcard : ((S : Set P)ᶜ).encard = g)
    (x : P) (hx : ∀ k : ℕ, (x : G) ≠ c ^ k) :
    x ∈ S := by
  have hpow_inj := pow_injective_of_pos c hpow
  have hfin : ((S : Set P)ᶜ).Finite :=
    Set.encard_ne_top_iff.mp (by rw [hcard]; exact ENat.natCast_ne_top g)
  let f1 : ℕ → P := fun k => ⟨c ^ k, P.pow_mem hc k⟩
  let f2 : ℕ → P := fun k => ⟨(x : G) * (c ^ k)⁻¹, (harch x x.2 hx).1 k⟩
  have hf1_inj : Function.Injective f1 := by
    intro a b hab
    exact hpow_inj (congrArg Subtype.val hab)
  have hf2_inj : Function.Injective f2 := by
    intro a b hab
    have hG : (x : G) * (c ^ a)⁻¹ = (x : G) * (c ^ b)⁻¹ := congrArg Subtype.val hab
    have hinv : (c ^ a)⁻¹ = (c ^ b)⁻¹ := mul_left_cancel hG
    exact hpow_inj (inv_injective hinv)
  have hUfin : ((f1 ⁻¹' (S : Set P)ᶜ) ∪ (f2 ⁻¹' (S : Set P)ᶜ)).Finite :=
    (hfin.preimage hf1_inj.injOn).union (hfin.preimage hf2_inj.injOn)
  obtain ⟨k, hk⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ hUfin.toFinset
  have hknot : k ∉ (f1 ⁻¹' (S : Set P)ᶜ) ∪ (f2 ⁻¹' (S : Set P)ᶜ) := by
    simpa using hk
  have hf1S : f1 k ∈ S := by
    by_contra hnot
    exact hknot (Or.inl hnot)
  have hf2S : f2 k ∈ S := by
    by_contra hnot
    exact hknot (Or.inr hnot)
  have hmulEq : f2 k * f1 k = x := by
    apply Subtype.ext
    change ((x : G) * (c ^ k)⁻¹) * c ^ k = (x : G)
    exact inv_mul_cancel_right (x : G) (c ^ k)
  rw [← hmulEq]
  exact S.mul_mem hf2S hf1S

private lemma clause4_general :
    ∀ (G : Type*) [Group G] (P : Submonoid G) (c : G),
      c ∈ P →
      (∀ k : ℕ, c ^ k ≠ 1 ↔ 0 < k) →
      (∀ x : G, x ∈ P → (∀ k : ℕ, x ≠ c ^ k) →
        (∀ k : ℕ, x * (c ^ k)⁻¹ ∈ P) ∧
        (∀ y : G, y ∈ P → ∀ k : ℕ, x * y ≠ c ^ k ∧ y * x ≠ c ^ k)) →
      ∀ g : ℕ,
        (∀ S : Submonoid P, ((S : Set P)ᶜ).encard = g →
          ∀ x : P, (∀ k : ℕ, (x : G) ≠ c ^ k) → x ∈ S) ∧
        Nonempty ({S : Submonoid P | ((S : Set P)ᶜ).encard = g} ≃
          {T : AddSubmonoid ℕ | ((T : Set ℕ)ᶜ).encard = g}) ∧
        {S : Submonoid P | ((S : Set P)ᶜ).encard = g}.Finite := by
  intro G _ P c hc hpow harch g
  have habs := cone_absorption P c hc hpow harch g
  have hpow_inj := pow_injective_of_pos c hpow
  let f1 : ℕ → P := fun k => ⟨c ^ k, P.pow_mem hc k⟩
  have hf1_inj : Function.Injective f1 := by
    intro a b hab
    exact hpow_inj (congrArg Subtype.val hab)
  let phi : Submonoid P → AddSubmonoid ℕ := fun S =>
    { carrier := {k : ℕ | f1 k ∈ S}
      zero_mem' := by
        have h0 : f1 0 = 1 := Subtype.ext (pow_zero c)
        rw [Set.mem_ofPred_eq, h0]
        exact S.one_mem
      add_mem' := by
        intro a b ha hb
        have hadd : f1 (a + b) = f1 a * f1 b := Subtype.ext (pow_add c a b)
        rw [Set.mem_ofPred_eq, hadd]
        exact S.mul_mem ha hb }
  let psi : AddSubmonoid ℕ → Submonoid P := fun T =>
    { carrier := {x : P | (∀ k : ℕ, (x : G) ≠ c ^ k) ∨ ∃ k ∈ T, (x : G) = c ^ k}
      one_mem' := Or.inr ⟨0, T.zero_mem, (pow_zero c).symm⟩
      mul_mem' := by
        intro x y hx hy
        rcases hx with hx0 | ⟨a, ha, hxa⟩
        · left
          intro k
          exact ((harch x x.2 hx0).2 y y.2 k).1
        · rcases hy with hy0 | ⟨b, hb, hyb⟩
          · left
            intro k
            exact ((harch y y.2 hy0).2 x x.2 k).2
          · right
            refine ⟨a + b, T.add_mem ha hb, ?_⟩
            change (x : G) * (y : G) = c ^ (a + b)
            rw [hxa, hyb, pow_add] }
  have hphi_card : ∀ S : Submonoid P, ((S : Set P)ᶜ).encard = g →
      ((phi S : Set ℕ)ᶜ).encard = g := by
    intro S hS
    have hImg : f1 '' ((phi S : Set ℕ)ᶜ) = (S : Set P)ᶜ := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · intro hx
        have hnotall : ¬ ∀ k : ℕ, (x : G) ≠ c ^ k := fun hall => hx (habs S hS x hall)
        push Not at hnotall
        obtain ⟨k, hk⟩ := hnotall
        have hfx : f1 k = x := Subtype.ext hk.symm
        refine ⟨k, ?_, hfx⟩
        change f1 k ∉ S
        rw [hfx]
        exact hx
    rw [← hS, ← hImg]
    exact (hf1_inj.injOn.encard_image).symm
  have hpsi_card : ∀ T : AddSubmonoid ℕ, ((T : Set ℕ)ᶜ).encard = g →
      ((psi T : Set P)ᶜ).encard = g := by
    intro T hT
    have hImg : f1 '' ((T : Set ℕ)ᶜ) = (psi T : Set P)ᶜ := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        intro hmem
        rcases hmem with hall | ⟨m, hm, hkm⟩
        · exact hall k rfl
        · have hEq : k = m := hpow_inj hkm
          exact hk (hEq ▸ hm)
      · intro hx
        have hnotall : ¬ ∀ k : ℕ, (x : G) ≠ c ^ k := fun hall => hx (Or.inl hall)
        push Not at hnotall
        obtain ⟨k, hk⟩ := hnotall
        refine ⟨k, ?_, Subtype.ext hk.symm⟩
        intro hkT
        exact hx (Or.inr ⟨k, hkT, hk⟩)
    rw [← hT, ← hImg]
    exact hf1_inj.injOn.encard_image
  let e : {S : Submonoid P | ((S : Set P)ᶜ).encard = g} ≃
      {T : AddSubmonoid ℕ | ((T : Set ℕ)ᶜ).encard = g} :=
    { toFun := fun S => ⟨phi S.1, hphi_card S.1 S.2⟩
      invFun := fun T => ⟨psi T.1, hpsi_card T.1 T.2⟩
      left_inv := by
        rintro ⟨S, hS⟩
        apply Subtype.ext
        apply SetLike.ext
        intro x
        constructor
        · intro hx
          rcases hx with hall | ⟨k, hk, hxk⟩
          · exact habs S hS x hall
          · have hfx : f1 k = x := Subtype.ext hxk.symm
            rw [← hfx]
            exact hk
        · intro hx
          by_cases hall : ∀ k : ℕ, (x : G) ≠ c ^ k
          · exact Or.inl hall
          · push Not at hall
            obtain ⟨k, hxk⟩ := hall
            have hfx : f1 k = x := Subtype.ext hxk.symm
            refine Or.inr ⟨k, ?_, hxk⟩
            change f1 k ∈ S
            rw [hfx]
            exact hx
      right_inv := by
        rintro ⟨T, hT⟩
        apply Subtype.ext
        apply SetLike.ext
        intro k
        constructor
        · intro hk
          rcases hk with hall | ⟨m, hm, hkm⟩
          · exact absurd rfl (hall k)
          · exact (hpow_inj hkm) ▸ hm
        · intro hk
          exact Or.inr ⟨k, hk, rfl⟩ }
  have hfinN : Finite {T : AddSubmonoid ℕ | ((T : Set ℕ)ᶜ).encard = g} :=
    (clause1_nat g).to_subtype
  have hfinP : {S : Submonoid P | ((S : Set P)ᶜ).encard = g}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  exact ⟨habs, ⟨e⟩, hfinP⟩

private lemma heisPosCone_iff (x : Heis3) :
    x ∈ heisPosCone ↔ 0 < x.a ∨ (0 = x.a ∧ (0 < x.b ∨ (0 = x.b ∧ 0 ≤ x.c))) :=
  Iff.rfl

private lemma heisPosCone_not_fg (F : Finset heisPosCone) :
    Submonoid.closure (F : Set heisPosCone) ≠ ⊤ := by
  intro htop
  let K : ℤ := ∑ x ∈ F, |x.1.c|
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have ha0 : ∀ x : heisPosCone, 0 ≤ x.1.a := by
    intro x
    rcases (heisPosCone_iff x.1).mp x.2 with h | ⟨h, _⟩
    · linarith
    · linarith
  have hinv : ∀ x ∈ Submonoid.closure (F : Set heisPosCone),
      x.1.a = 0 → 0 ≤ x.1.c + K * x.1.b := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
        intro hy0
        have hyF : y ∈ F := hy
        have hyle : |y.1.c| ≤ K :=
          Finset.single_le_sum (fun z _ => abs_nonneg z.1.c) hyF
        have hneg : -y.1.c ≤ K := le_trans (neg_le_abs y.1.c) hyle
        rcases (heisPosCone_iff y.1).mp y.2 with hya | ⟨_, hyb | ⟨hyb, hyc⟩⟩
        · linarith
        · have hb1 : 1 ≤ y.1.b := by omega
          nlinarith
        · have hb0 : y.1.b = 0 := hyb.symm
          rw [hb0, mul_zero, add_zero]
          exact hyc
    | one =>
        intro _
        change 0 ≤ (0 : ℤ) + K * 0
        omega
    | mul y z _ _ ihy ihz =>
        intro hyz0
        have hya : 0 ≤ y.1.a := ha0 y
        have hza : 0 ≤ z.1.a := ha0 z
        have hyza : y.1.a + z.1.a = 0 := hyz0
        have hy0 : y.1.a = 0 := by omega
        have hz0 : z.1.a = 0 := by omega
        have hy_ineq := ihy hy0
        have hz_ineq := ihz hz0
        change 0 ≤ (y.1.c + z.1.c + y.1.a * z.1.b) + K * (y.1.b + z.1.b)
        rw [hy0, zero_mul, add_zero]
        linarith
  let z : heisPosCone :=
    ⟨⟨0, 1, -K - 1⟩, (heisPosCone_iff _).mpr (Or.inr ⟨rfl, Or.inl zero_lt_one⟩)⟩
  have hzmem : z ∈ Submonoid.closure (F : Set heisPosCone) := by
    rw [htop]
    trivial
  have hz_ineq := hinv z hzmem rfl
  change 0 ≤ (-K - 1) + K * 1 at hz_ineq
  linarith

private lemma heis_c_pow (k : ℕ) :
    (Heis3.mk 0 0 1) ^ k = Heis3.mk 0 0 (k : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, ih]
      change Heis3.mk (0 + 0) (0 + 0) ((k : ℤ) + 1 + 0 * 0) = Heis3.mk 0 0 ((k + 1 : ℕ) : ℤ)
      simp [Nat.cast_succ]

private lemma clause4_heis :
    (∀ F : Finset heisPosCone, Submonoid.closure (F : Set heisPosCone) ≠ ⊤) ∧
    ∀ g : ℕ,
      Nonempty ({S : Submonoid heisPosCone | ((S : Set heisPosCone)ᶜ).encard = g} ≃
        {T : AddSubmonoid ℕ | ((T : Set ℕ)ᶜ).encard = g}) ∧
      {S : Submonoid heisPosCone | ((S : Set heisPosCone)ᶜ).encard = g}.Finite := by
  refine ⟨heisPosCone_not_fg, ?_⟩
  let c : Heis3 := ⟨0, 0, 1⟩
  have hc : c ∈ heisPosCone := (heisPosCone_iff c).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, zero_le_one⟩⟩)
  have hpow : ∀ k : ℕ, c ^ k ≠ 1 ↔ 0 < k := by
    intro k
    rw [heis_c_pow k]
    constructor
    · intro hne
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      exact hne rfl
    · intro hpos hEq
      have hc0 : (k : ℤ) = 0 := by
        injection hEq
      omega
  have harch : ∀ x : Heis3, x ∈ heisPosCone → (∀ k : ℕ, x ≠ c ^ k) →
      (∀ k : ℕ, x * (c ^ k)⁻¹ ∈ heisPosCone) ∧
      (∀ y : Heis3, y ∈ heisPosCone → ∀ k : ℕ, x * y ≠ c ^ k ∧ y * x ≠ c ^ k) := by
    intro x hx hnotpow
    have hgt : 0 < x.a ∨ (0 = x.a ∧ 0 < x.b) := by
      rcases (heisPosCone_iff x).mp hx with hxa | ⟨hxa, hxb | ⟨hxb, hxc⟩⟩
      · exact Or.inl hxa
      · exact Or.inr ⟨hxa, hxb⟩
      · exfalso
        have hk : x = c ^ x.c.toNat := by
          rw [heis_c_pow]
          rcases x with ⟨xa, xb, xc⟩
          have hxa' : xa = 0 := hxa.symm
          have hxb' : xb = 0 := hxb.symm
          have hxc' : ((xc.toNat : ℕ) : ℤ) = xc := Int.toNat_of_nonneg hxc
          subst hxa'
          subst hxb'
          rw [hxc']
        exact hnotpow x.c.toNat hk
    refine ⟨?_, ?_⟩
    · intro k
      rw [heis_c_pow k]
      change 0 < x.a + -0 ∨ (0 = x.a + -0 ∧
        (0 < x.b + -0 ∨ (0 = x.b + -0 ∧ 0 ≤ x.c + (-(k : ℤ) + 0 * 0) + x.a * -0)))
      rcases hgt with hxa | ⟨hxa, hxb⟩
      · left; linarith
      · right; exact ⟨by linarith, Or.inl (by linarith)⟩
    · intro y hy k
      have hy_ab : 0 ≤ y.a ∧ (y.a = 0 → 0 ≤ y.b) := by
        rcases (heisPosCone_iff y).mp hy with hya | ⟨hya, hyb | ⟨hyb, _⟩⟩
        · exact ⟨by linarith, fun h => by linarith⟩
        · exact ⟨by linarith, fun _ => by linarith⟩
        · exact ⟨by linarith, fun _ => by linarith⟩
      constructor
      · intro hEq
        rw [heis_c_pow k] at hEq
        have ha : x.a + y.a = 0 := by
          have := congrArg Heis3.a hEq
          exact this
        have hb : x.b + y.b = 0 := by
          have := congrArg Heis3.b hEq
          exact this
        rcases hgt with hxa | ⟨hxa, hxb⟩
        · linarith
        · have hya0 : y.a = 0 := by linarith
          have hyb0 : 0 ≤ y.b := hy_ab.2 hya0
          linarith
      · intro hEq
        rw [heis_c_pow k] at hEq
        have ha : y.a + x.a = 0 := by
          have := congrArg Heis3.a hEq
          exact this
        have hb : y.b + x.b = 0 := by
          have := congrArg Heis3.b hEq
          exact this
        rcases hgt with hxa | ⟨hxa, hxb⟩
        · linarith
        · have hya0 : y.a = 0 := by linarith
          have hyb0 : 0 ≤ y.b := hy_ab.2 hya0
          linarith
  intro g
  have hres := clause4_general Heis3 heisPosCone c hc hpow harch g
  exact ⟨hres.2.1, hres.2.2⟩

end OMA.P_mo_397528_c2

theorem OMA.solution : type_of% @OMA.S_mo_397528_c2.main := by
  exact ⟨OMA.P_mo_397528_c2.clause1_fin_pow,
    OMA.P_mo_397528_c2.clause2_main,
    OMA.P_mo_397528_c2.clause3_main,
    ⟨OMA.P_mo_397528_c2.clause4_general, OMA.P_mo_397528_c2.clause4_heis⟩⟩
