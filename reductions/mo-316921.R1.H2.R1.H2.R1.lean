import OMAReductions.R_mo_316921_R1_H2_R1
import Mathlib

-- Reduction mo-316921.R1.H2.R1.H2.R1 of step mo-316921.R1.H2.R1.H2
-- Credit: @Aranduil

/-!
# Distinct powers via two exchanges and one reserved exponent

In the problem of Sun (arXiv:1811.10503), group the inputs according
to the cyclic subgroup generated. See also the comment by M. Farrokhi
D. G. on MathOverflow 316921, Ma (arXiv:2611.13582), and the related
allocation and local lemma approach by @koganei in PR 275321.

Here the elementary two-exchange argument gives a transversal when
every class has size at most (n+3)/4. Otherwise we can work with
just a single maximum class, even in a tie, by reserving only the
exponent 1. Minimality allows us to require a collision in every
proper nontrivial quotient in the composite case.

Motivation for reserving 1: see Theorem 6.7 of arXiv:2204.09666 by
Müyesser and Pokrovskiy. In the units modulo m, neither obstruction
there can arise on the exponent side. A coset of even size containing
1 contains a nonidentity involution. But 2 ≤ y ≤ n implies y² is
not congruent to 1, since every prime factor of m exceeds n+1.
This observation and the external theorem are not needed below.
-/

namespace OMA.R_mo_316921_R1_H2_R1_H2_R1
open Finset Equiv
open scoped Classical
noncomputable section

/-- Prime modulus. The assigned exponents form a set of more than
one quarter of the initial interval, and include 1. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] (n m : ℕ), 3 ≤ Fintype.card I → Fintype.card I ≤ n →
    n+4 ≤ 4*Fintype.card I → m.Prime → n+1 < m.minFac → m ≤ n^n →
    ∀ x y : I → ℕ, (∀ i, (x i).Coprime m) →
    Function.Injective (fun i => x i % m) →
    Function.Injective y → (∀ i, 1 ≤ y i ∧ y i ≤ n) → (∃ i, y i = 1) →
    ∃ t : Perm I, Function.Injective (fun i => (x i * y (t i)) % m)

/-- Composite modulus minimal with respect to separating the inputs. -/
def H2 : Prop :=
  ∀ (I : Type) [Fintype I] (n m : ℕ), 3 ≤ Fintype.card I → Fintype.card I ≤ n →
    n+4 ≤ 4*Fintype.card I → 1 < m → ¬m.Prime → n+1 < m.minFac → m ≤ n^n →
    ∀ x y : I → ℕ, (∀ i, (x i).Coprime m) →
    Function.Injective (fun i => x i % m) →
    (∀ d : ℕ, d ∣ m → 1 < d → d < m → ¬Function.Injective (fun i => x i % d)) →
    Function.Injective y → (∀ i, 1 ≤ y i ∧ y i ≤ n) → (∃ i, y i = 1) →
    ∃ t : Perm I, Function.Injective (fun i => (x i * y (t i)) % m)

variable {I X : Type*} [Fintype I]

lemma minimal_modulus (prime : H1) (composite : H2)
    (J : Type) [Fintype J] (n m : ℕ)
    (three : 3 ≤ Fintype.card J) (le : Fintype.card J ≤ n)
    (large : n+4 ≤ 4*Fintype.card J) (nm : 1 < m) (hp : n+1 < m.minFac) (ub : m ≤ n^n)
    (x y : J → ℕ) (cop : ∀ i, (x i).Coprime m)
    (inj : Function.Injective (fun i => x i % m))
    (yin : Function.Injective y) (yb : ∀ i, 1 ≤ y i ∧ y i ≤ n) (yo : ∃ i, y i = 1) :
    ∃ t : Perm J, Function.Injective (fun i => (x i * y (t i)) % m) := by
  let ok (d : ℕ) := d ∣ m ∧ 1 < d ∧ Function.Injective (fun i => x i % d)
  have ex : ∃ d, ok d := ⟨m,dvd_rfl,nm,inj⟩
  let d := Nat.find ex
  obtain ⟨dvd,pos,ix⟩ := (show ok d from Nat.find_spec ex)
  have pc : ∀ i, (x i).Coprime d := fun i => (cop i).of_dvd_right dvd
  have dp : n+1 < d.minFac := hp.trans_le
    (Nat.minFac_le_of_dvd (Nat.minFac_prime pos.ne').two_le (dvd_trans (Nat.minFac_dvd _) dvd))
  have top := (Nat.le_of_dvd (by omega : 0 < m) dvd).trans ub
  have small (u : ℕ) (ud : u ∣ d) (up : 1 < u) (lt : u < d) :
      ¬Function.Injective (fun i => x i % u) :=
    fun h => Nat.find_min ex lt ⟨dvd_trans ud dvd,up,h⟩
  have sol : ∃ t : Perm J, Function.Injective (fun i => (x i * y (t i)) % d) := by
    by_cases p : d.Prime
    · exact prime J n d three le large p dp top x y pc ix yin yb yo
    exact composite J n d three le large pos p dp top x y pc ix small yin yb yo
  obtain ⟨t,ht⟩ := sol
  exact ⟨t,fun _ _ e => ht (Nat.ModEq.of_dvd dvd e)⟩

/-! ## Reserve position f in one largest class R -/

set_option maxHeartbeats 700000 in
lemma reserve (T : I → I → X) (C : I → Finset I)
    (near : ∀ i j a b, T i a = T j b → j ∈ C i)
    (active : ∀ i j a b, i ≠ j → T i a = T j b → Function.Injective (T i))
    (R : Finset I) (r f : I) (hr : r ∈ R) (bound : ∀ i, (C i).card ≤ R.card) :
    ∃ σ : Perm I, σ r = f ∧ ∀ i ∉ R, ∀ j ∉ R, T i (σ i) = T j (σ j) → i = j := by
  let L := univ \ R
  let score := fun σ : Perm I => (L.image fun a => T a (σ a)).card
  let A := univ.filter fun σ : Perm I => σ r = f
  have ne : A.Nonempty := ⟨swap r f,by simp [A]⟩
  obtain ⟨σ,mem,mx⟩ := exists_max_image A score ne
  have hit := (mem_filter.mp mem).2
  refine ⟨σ,hit,?_⟩
  intro i hi j hj eq
  by_contra diff
  have rinj := active i j _ _ diff eq
  let D := L.image fun a => T a (σ a)
  have full (k) (hk : k ∈ R.erase r) : T i (σ k) ∈ D := by
    by_contra new
    have kR := mem_of_mem_erase hk
    let τ := (swap i k).trans σ
    have ta : τ ∈ A := mem_filter.mpr ⟨mem_univ _,by
      simp only [τ,coe_trans,Function.comp_apply,swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hr hi) (ne_of_mem_erase hk).symm,hit]⟩
    have sub : insert (T i (σ k)) D ⊆ L.image fun a => T a (τ a) := by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,by simp [τ,h]⟩
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      by_cases bi : b = i
      · subst b
        exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,by
          simp only [τ,coe_trans,Function.comp_apply,swap_apply_of_ne_of_ne (Ne.symm diff)
            (ne_of_mem_of_not_mem kR hj).symm,eq]⟩
      exact mem_image.mpr ⟨b,hb,by
        simp only [τ,coe_trans,Function.comp_apply,swap_apply_of_ne_of_ne bi
          (ne_of_mem_of_not_mem kR (mem_sdiff.mp hb).2).symm]⟩
    have bad : (insert (T i (σ k)) D).card ≤ D.card := (card_le_card sub).trans (mx τ ta)
    rw [card_insert_of_notMem new] at bad
    omega
  have le : (insert i (R.erase r)).card ≤ ((C i).image fun a => T a (σ a)).card := by
    apply card_le_card_of_injOn (fun k => T i (σ k))
    · intro k hk
      rcases mem_insert.mp hk with h|h
      · subst k
        exact mem_image.mpr ⟨i,near i i (σ i) (σ i) rfl,rfl⟩
      obtain ⟨a,_,e⟩ := mem_image.mp (full k h)
      exact mem_image.mpr ⟨a,near i a _ _ e.symm,e⟩
    · exact (rinj.comp σ.injective).injOn
  have sm : ((C i).image fun a => T a (σ a)).card < (C i).card := by
    refine lt_of_le_of_ne card_image_le ?_
    intro e
    exact diff (card_image_iff.mp e (near i i (σ i) (σ i) rfl) (near _ _ _ _ eq) eq)
  rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hi),card_erase_of_mem hr,
    Nat.sub_add_cancel (card_pos.mpr ⟨r,hr⟩)] at le
  exact (not_lt_of_ge (bound i)) (le.trans_lt sm)

/-! ## One exchange from a repeated color -/

set_option maxHeartbeats 800000 in
lemma better (T : I → I → X) (rows : ∀ i, Function.Injective (T i))
    (σ : Perm I)
    (maximal : ∀ τ : Perm I, (univ.image fun a => T a (τ a)).card ≤
      (univ.image fun a => T a (σ a)).card)
    (i z : I) (dup : T i (σ i) = T z (σ z)) (ne : i ≠ z)
    (j : I) (dis : ∀ a b, T i a ≠ T j b)
    (fresh : T i (σ j) ∉ univ.image fun x => T x (σ x)) :
    let τ := (swap i j).trans σ
    let A := univ.image fun a => T a (σ a)
    let B := univ.image fun a => T a (τ a)
    (∀ ρ : Perm I, (univ.image fun a => T a (ρ a)).card ≤ B.card) ∧
    B ⊆ insert (T i (σ j)) A ∧
    ∃ k, k ≠ i ∧ k ≠ j ∧ T j (σ i) = T k (σ k) := by
  let τ := (swap i j).trans σ
  let A := univ.image fun a => T a (σ a)
  let B := univ.image fun a => T a (τ a)
  have ij : i ≠ j := fun e => by subst j; exact dis (σ i) (σ i) rfl
  have zj : z ≠ j := fun e => by subst z; exact dis _ _ dup
  have ti : τ i = σ j := by simp [τ]
  have tj : τ j = σ i := by simp [τ]
  have keep : insert (T i (σ j)) A ⊆ insert (T j (σ j)) B := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,by rw [ti,h]⟩)
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    by_cases aj : a = j
    · exact mem_insert.mpr (.inl (by rw [aj]))
    by_cases ai : a = i
    · exact mem_insert_of_mem (mem_image.mpr ⟨z,mem_univ _,by
        simp only [τ,coe_trans,Function.comp_apply,swap_apply_of_ne_of_ne ne.symm zj,ai,dup]⟩)
    exact mem_insert_of_mem (mem_image.mpr ⟨a,mem_univ _,by
      simp only [τ,coe_trans,Function.comp_apply,swap_apply_of_ne_of_ne ai aj]⟩)
  have eq : insert (T i (σ j)) A = insert (T j (σ j)) B := by
    apply eq_of_subset_of_card_le keep
    rw [card_insert_of_notMem fresh]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (maximal τ))
  have old : A.card ≤ B.card := by
    have a := card_insert_le (T j (σ j)) B
    rw [← eq,card_insert_of_notMem fresh] at a
    exact Nat.le_of_succ_le_succ a
  refine ⟨fun ρ => (maximal ρ).trans old,by rw [eq]; exact subset_insert _ _,?_⟩
  have hit : T j (σ i) ∈ insert (T i (σ j)) A := by
    rw [eq]
    exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,by rw [tj]⟩)
  obtain ⟨k,_,e⟩ := mem_image.mp ((mem_insert.mp hit).resolve_left (dis _ _).symm)
  have ki : k ≠ i := fun h => by subst k; exact dis _ _ e
  have kj : k ≠ j := fun h => by subst k; exact ij (σ.injective (rows j e.symm))
  exact ⟨k,ki,kj,e.symm⟩

lemma rowCost (T : I → I → X) (rows : ∀ i, Function.Injective (T i))
    (C : I → Finset I) (near : ∀ i j a b, T i a = T j b → j ∈ C i)
    (σ : Perm I) (i : I) :
    let A := univ.image fun x => T x (σ x)
    (univ.filter fun j => T i (σ j) ∈ A).card ≤ (C i).card ∧
    (∀ z, T i (σ i) = T z (σ z) → i ≠ z →
      (univ.filter fun j => T i (σ j) ∈ A).card < (C i).card) := by
  let A := univ.image fun x => T x (σ x)
  let B := univ.filter fun j => T i (σ j) ∈ A
  have h : B.card ≤ ((C i).image fun x => T x (σ x)).card := by
    apply card_le_card_of_injOn (fun j => T i (σ j))
    · intro j hj
      obtain ⟨a,_,eq⟩ := mem_image.mp (mem_filter.mp hj).2
      exact mem_image.mpr ⟨a,near i a _ _ eq.symm,eq⟩
    · exact (rows i |>.comp σ.injective).injOn
  refine ⟨h.trans card_image_le,?_⟩
  intro z hz ne
  refine h.trans_lt (lt_of_le_of_ne card_image_le ?_)
  intro e
  exact ne (card_image_iff.mp e
    (near i i (σ i) (σ i) rfl) (near i z _ _ hz) hz)

set_option maxHeartbeats 500000 in
lemma candidates (T : I → I → X) (rows : ∀ i, Function.Injective (T i))
    (C : I → Finset I) (near : ∀ i j a b, T i a = T j b → j ∈ C i)
    (σ : Perm I) (i z : I) (dup : T i (σ i) = T z (σ z)) (ne : i ≠ z) :
    ∃ J : Finset I, Fintype.card I < J.card + 2*(C i).card ∧
    (∀ j ∈ J, (∀ a b, T i a ≠ T j b) ∧ T i (σ j) ∉ univ.image fun x => T x (σ x)) := by
  let A := univ.image fun x => T x (σ x)
  let B := univ.filter fun j => T i (σ j) ∈ A
  let J := univ \ (C i ∪ B)
  have c : Fintype.card I < J.card + 2*(C i).card := by
    have t : B.card < (C i).card := (rowCost T rows C near σ i).2 z dup ne
    have d : J.card + (C i ∪ B).card = Fintype.card I := by
      rw [show J = _ from rfl,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
    have := card_union_le (C i) B
    omega
  refine ⟨J,c,?_⟩
  intro j hj
  have a := (mem_sdiff.mp hj).2
  exact ⟨fun x y e => a (mem_union_left _ (near _ _ _ _ e)),
    fun e => a (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))⟩

lemma columnCost (T : I → I → X) (rows : ∀ i, Function.Injective (T i))
    (C : I → Finset I) (near : ∀ i j a b, T i a = T j b → j ∈ C i)
    (σ : Perm I)
    (maximal : ∀ τ : Perm I, (univ.image fun a => T a (τ a)).card ≤
      (univ.image fun a => T a (σ a)).card)
    (i z : I) (dup : T i (σ i) = T z (σ z)) (ne : i ≠ z) :
    let A := univ.image fun x => T x (σ x)
    Fintype.card I + 1 < (univ.filter fun j => T j (σ i) ∈ A).card + 2*(C i).card := by
  obtain ⟨J,sz,avoid⟩ := candidates T rows C near σ i z dup ne
  have out : i ∉ J := fun h => (avoid i h).1 (σ i) (σ i) rfl
  have e : Fintype.card I + 1 < (insert i J).card + 2*(C i).card := by
    rw [card_insert_of_notMem out]
    omega
  refine lt_of_lt_of_le e (Nat.add_le_add_right (card_le_card ?_) _)
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  obtain ⟨k,_,_,e⟩ := (better T rows σ maximal i z dup ne j (avoid j hj).1 (avoid j hj).2).2.2
  exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨k,mem_univ _,e.symm⟩⟩

lemma rise (T : I → I → X) (rows : ∀ i, Function.Injective (T i))
    (cols : ∀ e, Function.Injective (fun i => T i e))
    (C : I → Finset I) (near : ∀ i j a b, T i a = T j b → j ∈ C i)
    (σ : Perm I)
    (maximal : ∀ τ : Perm I, (univ.image fun a => T a (τ a)).card ≤
      (univ.image fun a => T a (σ a)).card)
    (i z : I) (dup : T i (σ i) = T z (σ z)) (ne : i ≠ z) :
    let A := univ.image fun a => T a (σ a)
    ∃ U : Finset I, i ∉ U ∧ Fintype.card I < U.card + 2*(C i).card ∧
      ∀ k ∈ U, Fintype.card I < (univ.filter fun j => T j (σ k) ∈ A).card + 2*(C k).card := by
  let A := univ.image fun x => T x (σ x)
  obtain ⟨J,sz,avoid⟩ := candidates T rows C near σ i z dup ne
  let R (k : I) := Fintype.card I <
    (univ.filter fun j => T j (σ k) ∈ A).card + 2*(C k).card
  let U := univ.filter (fun k => k ≠ i ∧ R k)
  refine ⟨U,fun h => (mem_filter.mp h).2.1 rfl,?_,fun k h => (mem_filter.mp h).2.2⟩
  have step (j) (hj : j ∈ J) : ∃ k ∈ U, T j (σ i) = T k (σ k) := by
    obtain ⟨opt,sub,k,ki,kj,e⟩ := better T rows σ maximal i z dup ne j (avoid j hj).1 (avoid j hj).2
    let τ := (swap i j).trans σ
    have tk : τ k = σ k := by simp [τ,swap_apply_of_ne_of_ne ki kj]
    have tj : τ j = σ i := by simp [τ]
    have rep : T k (τ k) = T j (τ j) := by rw [tk,tj,e]
    have h := columnCost T rows C near τ opt k j rep kj
    let B := univ.image fun x => T x (τ x)
    let q := fun b => T b (σ k)
    have b : Fintype.card I + 1 < (univ.filter fun x => q x ∈ B).card + 2*(C k).card := by
      dsimp only at h
      rw [tk] at h
      exact h
    have inc : (univ.filter fun x => q x ∈ B).card ≤
        (univ.filter fun x => q x ∈ A).card + 1 := by
      let V := univ.filter fun x => q x = T i (σ j)
      have small : V.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
        cols (σ k) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
      have co : (univ.filter fun x => q x ∈ B) ⊆ (univ.filter fun x => q x ∈ A) ∪ V := by
        intro x hx
        rcases mem_insert.mp (sub (mem_filter.mp hx).2) with u|u
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,u⟩)
      exact (card_le_card co).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))
    have rk : R k := by
      change Fintype.card I < (univ.filter fun x => q x ∈ A).card + 2*(C k).card
      omega
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,ki,rk⟩,e⟩
  choose! f hf ef using step
  refine sz.trans_le (Nat.add_le_add_right (card_le_card_of_injOn f hf ?_) _)
  intro a ha b hb h
  exact cols (σ i) (by dsimp only; rw [ef a ha,ef b hb,h])

lemma totalCost (T : I → I → X) (rows : ∀ i, Function.Injective (T i))
    (C : I → Finset I) (near : ∀ i j a b, T i a = T j b → j ∈ C i)
    (same : ∀ i j, j ∈ C i → C j = C i)
    (σ : Perm I) (i z : I) (dup : T i (σ i) = T z (σ z)) (ne : i ≠ z) :
    let A := univ.image fun a => T a (σ a)
    (∑ k, (univ.filter fun j => T j (σ k) ∈ A).card) + (C i).card ≤ ∑ j, (C j).card := by
  let A := univ.image fun a => T a (σ a)
  let b := fun j => (univ.filter fun k => T j (σ k) ∈ A).card
  have e : (∑ k, (univ.filter fun j => T j (σ k) ∈ A).card) = ∑ j, b j := by
    simp only [card_filter,b]
    rw [sum_comm]
  have upper : ∑ j, (b j + if j ∈ C i then 1 else 0) ≤ ∑ j, (C j).card := by
    refine sum_le_sum fun j _ => ?_
    split
    · next h =>
      have less : ((C j).image fun a => T a (σ a)).card < (C j).card := by
        refine lt_of_le_of_ne card_image_le ?_
        intro eq
        apply ne
        apply card_image_iff.mp eq
        · rw [same i j h]; exact near i i (σ i) (σ i) rfl
        · rw [same i j h]; exact near i z _ _ dup
        · exact dup
      have hle : b j ≤ ((C j).image fun a => T a (σ a)).card := by
        apply card_le_card_of_injOn (fun k => T j (σ k))
        · intro k hk
          obtain ⟨a,_,he⟩ := mem_image.mp (mem_filter.mp hk).2
          exact mem_image.mpr ⟨a,near _ _ _ _ he.symm,he⟩
        · exact ((rows j).comp σ.injective).injOn
      exact Nat.succ_le_iff.mpr (hle.trans_lt less)
    · rw [add_zero]
      exact (rowCost T rows C near σ j).1
  rw [sum_add_distrib,sum_boole] at upper
  change (∑ k, (univ.filter fun j => T j (σ k) ∈ A).card) + _ ≤ _
  rw [e]
  simpa using upper

set_option maxHeartbeats 800000 in
theorem exchange_bound (T : I → I → X) (rows : ∀ i, Function.Injective (T i))
    (cols : ∀ e, Function.Injective (fun i => T i e))
    (C : I → Finset I) (near : ∀ i j a b, T i a = T j b → j ∈ C i)
    (same : ∀ i j, j ∈ C i → C j = C i)
    (K : ℕ) (bound : ∀ i, (C i).card ≤ K) (h : 4*K ≤ Fintype.card I + 3) :
    ∃ σ : Perm I, Function.Injective (fun i => T i (σ i)) := by
  obtain ⟨σ,_,opt⟩ := exists_max_image (univ : Finset (Perm I))
    (fun σ => (univ.image fun i => T i (σ i)).card) univ_nonempty
  have mx := fun τ => opt τ (mem_univ τ)
  refine ⟨σ,?_⟩
  by_contra fail
  obtain ⟨i,z,dup,ne⟩ := Function.not_injective_iff.mp fail
  let A := univ.image fun a => T a (σ a)
  let c (k : I) := (univ.filter fun j => T j (σ k) ∈ A).card
  let N := Fintype.card I
  have up : (∑ k, c k) + (C i).card ≤ N*K := by
    apply (totalCost T rows C near same σ i z dup ne).trans
    simpa [N] using (sum_le_sum (s := univ) fun k _ => bound k)
  have lb (k : I) : 1 ≤ c k := card_pos.mpr
    ⟨k,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩⟩
  have ci : N + 1 < c i + 2*(C i).card := columnCost T rows C near σ mx i z dup ne
  obtain ⟨U,out,sz,cu⟩ := rise T rows cols C near σ mx i z dup ne
  have kk : 2 ≤ K := (show 1 < (C i).card by
    exact one_lt_card.mpr ⟨i,near _ _ (σ i) _ rfl,z,near _ _ _ _ dup,ne⟩).trans_le (bound i)
  change 4*K ≤ N+3 at h
  change N < U.card + 2*(C i).card at sz
  let R := N+1-2*K
  have er : R+2*K = N+1 := by unfold R; omega
  have pr : 1 ≤ R := by omega
  have su : R ≤ U.card := by have := bound i; omega
  have low : (c i - 1) + R * (R-1) + N ≤ ∑ j, c j := by
    have e : ∑ j, c j = (∑ j, (c j-1)) + N := by
      have e' : ∑ j, c j = ∑ j, ((c j-1) + 1) := sum_congr rfl fun j _ =>
        (Nat.sub_add_cancel (lb j)).symm
      simpa only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,N] using e'
    rw [e]
    apply Nat.add_le_add_right
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s := insert i U) (fun j => Nat.zero_le (c j-1)))
    rw [sum_insert out]
    apply Nat.add_le_add_left
    have sizes : ∑ _ ∈ U, (R-1) ≤ ∑ j ∈ U, (c j-1) := by
      refine sum_le_sum fun k hk => ?_
      have ct : N < c k + 2*(C k).card := cu k hk
      have := bound k
      omega
    rw [sum_const,smul_eq_mul] at sizes
    exact (Nat.mul_le_mul_right _ su).trans sizes
  have high : R*R+N+K ≤ N*K := by
    have a : R + R*(R-1) = R*R := by rw [add_comm,← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pr]
    have := bound i
    have := lb i
    omega
  let d := N+3-4*K
  have ed : d+4*K = N+3 := by unfold d; omega
  have e : R+2 = d+2*K := by omega
  have e₂ := congrArg (fun a : ℕ => a*a) e
  have g := congrArg (fun a : ℕ => a*K) ed
  nlinarith only [e,e₂,ed,g,high,Nat.zero_le (d*d),Nat.mul_le_mul_left d kk,Nat.zero_le d]
/-! ## Sun's ordering problem -/

variable {G : Type*} [Group G] [Finite G] {n : ℕ}

omit [Finite G] in
lemma cyclic_pow (v : G) (nn : 1 < Nat.card G) {a : ℕ}
    (cop : (Nat.card G).Coprime a) :
    Subgroup.zpowers (v ^ a) = Subgroup.zpowers v := by
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
  obtain ⟨u,_,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop.symm nn
  have e : a*u ≡ 1 [MOD Nat.card G] := by
    exact eq.trans (Nat.mod_eq_of_lt nn).symm
  have f : (v^a)^u = v := by
    rw [← pow_mul]
    exact ((pow_eq_pow_iff_modEq (x := v)).mpr (e.of_dvd (orderOf_dvd_natCard v))).trans
      (pow_one _)
  apply Subgroup.zpowers_le.mpr
  have mem := Subgroup.pow_mem _ (Subgroup.mem_zpowers (v^a)) u
  rw [f] at mem
  exact mem

set_option maxHeartbeats 800000 in
theorem power_order (v : Fin n → G) (inj : Function.Injective v)
    (nn : 1 < Nat.card G) (hp : n+1 < (Nat.card G).minFac)
    (K : ℕ) (bound : ∀ i, (univ.filter fun j =>
      Subgroup.zpowers (v j) = Subgroup.zpowers (v i)).card ≤ K)
    (small : 4*K ≤ n+3) :
    ∃ σ : Perm (Fin n), Function.Injective (fun i => v i ^ ((σ i).val+1)) := by
  let C := fun i => univ.filter fun j => Subgroup.zpowers (v j) = Subgroup.zpowers (v i)
  let T := fun i (j : Fin n) => (v i ^ (j.val+1),if v i = 1 then j.val else 0)
  have cop (i : Fin n) : (Nat.card G).Coprime (i.val+1) :=
    Nat.coprime_of_lt_minFac (by omega) (by omega)
  have rows (i) : Function.Injective (T i) := by
    intro a b e
    by_cases h : v i = 1
    · apply Fin.ext
      simpa [T,h] using congrArg Prod.snd e
    have ord : 2 ≤ orderOf (v i) := by
      have q := orderOf_pos (v i)
      have ne := mt orderOf_eq_one_iff.mp h
      omega
    have big := hp.trans_le (Nat.minFac_le_of_dvd ord (orderOf_dvd_natCard (v i)))
    have eq : v i ^ (a.val+1) = v i ^ (b.val+1) := congrArg Prod.fst e
    exact Fin.ext (Nat.add_right_cancel
      ((pow_eq_pow_iff_modEq.mp eq).eq_of_lt_of_lt (by omega) (by omega)))
  have cols (e) : Function.Injective (fun i => T i e) := by
    intro i j eq
    exact inj ((powCoprime (G := G) (cop e)).injective (congrArg Prod.fst eq))
  have near (i j a b) (e : T i a = T j b) : j ∈ C i := by
    have f : v i ^ (a.val+1) = v j ^ (b.val+1) := congrArg Prod.fst e
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← cyclic_pow (v i) nn (cop a),← cyclic_pow (v j) nn (cop b),f]
  have same (i j) (h : j ∈ C i) : C j = C i := by
    unfold C
    rw [(mem_filter.mp h).2]
  obtain ⟨σ,h⟩ := exchange_bound T rows cols C near same K bound (by simpa using small)
  refine ⟨σ,?_⟩
  intro i j e
  change v i ^ ((σ i).val+1) = v j ^ ((σ j).val+1) at e
  have iff : v i = 1 ↔ v j = 1 := by
    have one (a : Fin n) (x : G) : x ^ (a.val+1) = 1 ↔ x = 1 := by
      refine ⟨fun h => (powCoprime (G := G) (cop a)).injective ?_,fun h => by rw [h,one_pow]⟩
      rw [powCoprime_apply,powCoprime_apply,h,one_pow]
    rw [← one (σ i),← one (σ j) (v j),e]
  by_cases hi : v i = 1
  · exact inj (hi.trans (iff.mp hi).symm)
  have hj := mt iff.mpr hi
  apply h
  simp only [T,e,if_neg hi,if_neg hj]

/-! ## The only matching still required is in one cyclic class -/

lemma replace_part {I' : Type} [Fintype I'] {G' : Type} [Group G'] [Finite G']
    (prime : H1) (composite : H2) (n : ℕ) (card : Nat.card G' ≤ n^n)
    (hp : n+1 < (Nat.card G').minFac)
    (three : 3 ≤ Fintype.card I') (ub : Fintype.card I' ≤ n)
    (large : n+4 ≤ 4*Fintype.card I')
    (g : G') (w : I' → G') (inj : Function.Injective w)
    (gen : ∀ i, Subgroup.zpowers (w i) = Subgroup.zpowers g)
    (y : I' → ℕ) (yin : Function.Injective y) (yb : ∀ i, 1 ≤ y i ∧ y i ≤ n) (yo : ∃ i, y i = 1) :
    ∃ t : Perm I', Function.Injective (fun i => w i ^ y (t i)) := by
  have non : orderOf g ≠ 1 := by
    intro h
    have e : ∀ i, w i = 1 := by
      intro i
      have mem := Subgroup.mem_zpowers (w i)
      rw [gen i,orderOf_eq_one_iff.mp h,Subgroup.zpowers_one_eq_bot] at mem
      exact Subgroup.mem_bot.mp mem
    have two : 1 < (univ : Finset I').card := by rw [card_univ]; omega
    obtain ⟨a,_,b,_,ne⟩ := one_lt_card.mp two
    exact ne (inj ((e a).trans (e b).symm))
  have lo : 1 < orderOf g := by have := orderOf_pos g; omega
  have high := (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard g)).trans card
  have p := hp.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime non).two_le
    (dvd_trans (Nat.minFac_dvd _) (orderOf_dvd_natCard g)))
  have rep (i : I') : ∃ b : ℕ, g^b = w i := by
    apply (Submonoid.mem_powers_iff _ _).mp
    apply mem_powers_iff_mem_zpowers.mpr
    rw [← gen i]
    exact Subgroup.mem_zpowers _
  choose x hx using rep
  have cop (i) : (x i).Coprime (orderOf g) := by
    have e : g ∈ Submonoid.powers (w i) := by
      rw [mem_powers_iff_mem_zpowers,gen i]
      exact Subgroup.mem_zpowers _
    obtain ⟨b,hb⟩ := (Submonoid.mem_powers_iff _ _).mp e
    apply Nat.coprime_of_mul_modEq_one b
    apply (pow_eq_pow_iff_modEq (x := g)).mp
    rw [pow_mul,hx,hb,pow_one]
  have xi : Function.Injective (fun i => x i % orderOf g) := by
    intro i j e
    apply inj
    rw [← hx,← hx j]
    exact pow_eq_pow_iff_modEq.mpr e
  obtain ⟨t,ht⟩ := minimal_modulus prime composite I' n (orderOf g)
    three ub large lo p high x y cop xi yin yb yo
  refine ⟨t,?_⟩
  intro i j eq
  change w i ^ y (t i) = w j ^ y (t j) at eq
  rw [← hx i,← hx j,← pow_mul,← pow_mul] at eq
  exact ht (pow_eq_pow_iff_modEq.mp eq)

set_option maxHeartbeats 900000 in
theorem finish_all {G' : Type} [Group G'] [Finite G']
    (prime : H1) (composite : H2)
    (v : Fin n → G') (inj : Function.Injective v)
    (hn : 7 ≤ n) (nn : 1 < Nat.card G') (hp : n+1 < (Nat.card G').minFac)
    (card : Nat.card G' ≤ n^n) :
    ∃ σ : Perm (Fin n), Function.Injective (fun i => v i ^ ((σ i).val+1)) := by
  have : NeZero n := ⟨by omega⟩
  let C := fun i => univ.filter fun j => Subgroup.zpowers (v j) = Subgroup.zpowers (v i)
  let T := fun i (a : Fin n) => v i ^ (a.val+1)
  have cop (i : Fin n) : (Nat.card G').Coprime (i.val+1) :=
    Nat.coprime_of_lt_minFac (by omega) (by omega)
  have active (i j a b) (ne : i ≠ j) (e : T i a = T j b) : Function.Injective (T i) := by
    have h : v i ≠ 1 := by
      intro eq
      have one : v j = 1 := by
        apply (powCoprime (G := G') (cop b)).injective
        change T j b = 1 ^ (b.val+1)
        rw [← e]
        simp [T,eq]
      exact ne (inj (eq.trans one.symm))
    have ord : 2 ≤ orderOf (v i) := by
      have q := orderOf_pos (v i)
      have u := mt orderOf_eq_one_iff.mp h
      omega
    have big := hp.trans_le (Nat.minFac_le_of_dvd ord (orderOf_dvd_natCard (v i)))
    intro x y f
    exact Fin.ext (Nat.add_right_cancel
      ((pow_eq_pow_iff_modEq.mp f).eq_of_lt_of_lt (by omega) (by omega)))
  have near (i j a b) (e : T i a = T j b) : j ∈ C i := by
    unfold T at e
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← cyclic_pow (v i) nn (cop a),← cyclic_pow (v j) nn (cop b),e]
  obtain ⟨r,_,best⟩ := exists_max_image univ (fun a => (C a).card) univ_nonempty
  let R := C r
  have bound : ∀ i, (C i).card ≤ R.card := fun i => best i (mem_univ _)
  by_cases small : 4*R.card ≤ n+3
  · exact power_order v inj nn hp _ bound small
  have hr : r ∈ R := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have ub : R.card ≤ n := by simpa using card_le_univ R
  obtain ⟨σ,one,out⟩ := reserve T C near active R r 0 hr bound
  let y := fun k : R => (σ k.val).val+1
  let w := fun k : R => v k.val
  have win : Function.Injective w := inj.comp Subtype.val_injective
  have gen (i : R) : Subgroup.zpowers (w i) = Subgroup.zpowers (v r) :=
    (mem_filter.mp i.property).2
  have yin : Function.Injective y :=
    fun _ _ e => Subtype.ext (σ.injective (Fin.ext (Nat.add_right_cancel e)))
  have yb (a) : 1 ≤ y a ∧ y a ≤ n := by unfold y; omega
  have yo : ∃ i, y i = 1 := ⟨⟨r,hr⟩,by simp [y,one]⟩
  obtain ⟨t,ht⟩ := replace_part prime composite n card hp (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; exact ub) (by rw [Fintype.card_coe]; omega)
    (v r) w win gen y yin yb yo
  let p : Perm (Fin n) := (Perm.ofSubtype t).trans σ
  refine ⟨p,?_⟩
  intro i j e
  change T i (p i) = T j (p j) at e
  have iff : i ∈ R ↔ j ∈ R := by
    have eq : Subgroup.zpowers (v j) = Subgroup.zpowers (v i) := (mem_filter.mp (near _ _ _ _ e)).2
    simp only [R,C,mem_filter,mem_univ,true_and,eq]
  by_cases hi : i ∈ R
  · have hj := iff.mp hi
    simp only [p,coe_trans,Function.comp_apply,Perm.ofSubtype_apply_of_mem _ hi,
      Perm.ofSubtype_apply_of_mem _ hj] at e
    exact congrArg Subtype.val (ht (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) e)
  · have hj := mt iff.mpr hi
    simp only [p,coe_trans,Function.comp_apply,Perm.ofSubtype_apply_of_not_mem _ hi,
      Perm.ofSubtype_apply_of_not_mem _ hj] at e
    exact out i hi j hj e

theorem main : H1 → H2 → OMA.R_mo_316921_R1_H2_R1.H2 := by
  intro prime composite G _ _ _ nn A big hp card _ n v E B _ _ _
  have inj : Function.Injective v := Subtype.val_injective.comp A.equivFin.symm.injective
  exact finish_all prime composite v inj big
    (by rwa [Nat.card_eq_fintype_card]) (by rwa [Nat.card_eq_fintype_card])
    (by rw [Nat.card_eq_fintype_card]; exact card)

end
end OMA.R_mo_316921_R1_H2_R1_H2_R1


