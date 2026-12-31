import OMAReductions.R_arxiv_2008_00573_c2_R2
import Mathlib

-- Proof of step arxiv-2008.00573-c2.R2.H1:
-- Realizes every single-vertex and single-face degree pair at non-positive Euler characteristic,
-- the three infinite regular toroidal families (6^n, 3^(2n)), (3^(2m), 6^m), and (4^n, 4^n),
-- and the high-maximum-degree family and its dual at all non-positive Euler characteristics,
-- via an online flag-map construction kit.

open scoped BigOperators
open OMA.S_arxiv_2008_00573_c2

namespace Arxiv200800573C2R2H1

namespace OnlineKit

/-! ### 1. Basic `SameOrbit`, duality, and relabeling helpers -/

lemma sameOrbit_refl {e : ℕ} (move : Fin 3 → Flag e → Flag e) (s : Finset (Fin 3))
    (a : Flag e) : SameOrbit move s a a :=
  Relation.ReflTransGen.refl

lemma sameOrbit_step {e : ℕ} {move : Fin 3 → Flag e → Flag e} {s : Finset (Fin 3)}
    {i : Fin 3} (hi : i ∈ s) (a : Flag e) : SameOrbit move s a (move i a) :=
  Relation.ReflTransGen.single ⟨i, hi, rfl⟩

lemma sameOrbit_map_iff {e e' : ℕ} {move₁ : Fin 3 → Flag e → Flag e}
    {move₂ : Fin 3 → Flag e' → Flag e'} {s₁ s₂ : Finset (Fin 3)}
    (φ : Flag e ≃ Flag e') (perm : Fin 3 → Fin 3) (hperm : ∀ i, i ∈ s₁ ↔ perm i ∈ s₂)
    (hsurj : Function.Surjective perm)
    (hcomm : ∀ i a, φ (move₁ i a) = move₂ (perm i) (φ a))
    (a b : Flag e) :
    SameOrbit move₁ s₁ a b ↔ SameOrbit move₂ s₂ (φ a) (φ b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih =>
      rcases hxy with ⟨i, hi, rfl⟩
      exact Relation.ReflTransGen.tail ih ⟨perm i, (hperm i).mp hi, (hcomm i _).symm⟩
  · intro h
    have hgen : ∀ x y, Relation.ReflTransGen (fun u v => ∃ j ∈ s₂, move₂ j u = v) x y →
        SameOrbit move₁ s₁ (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b_mid c_end _ hstep ih =>
        rcases hstep with ⟨j, hj, rfl⟩
        rcases hsurj j with ⟨i, rfl⟩
        have hstep1 : move₁ i (φ.symm b_mid) = φ.symm (move₂ (perm i) b_mid) := by
          apply φ.injective
          simp [hcomm]
        exact Relation.ReflTransGen.tail ih ⟨i, (hperm i).mpr hj, hstep1⟩
    simpa using hgen (φ a) (φ b) h

def dual {e : ℕ} (M : FlagMap e) : FlagMap e where
  move i := M.move (match i with | 0 => 2 | 1 => 1 | 2 => 0)
  involutive i := by fin_cases i <;> exact M.involutive _
  noFixedPoint i a := by fin_cases i <;> exact M.noFixedPoint _ a
  commute a := (M.commute a).symm
  edgeOrbitSizeFour a := by
    change M.move 2 (M.move 0 a) ≠ a
    rw [← M.commute a]
    exact M.edgeOrbitSizeFour a
  connected a b := by
    let p : Fin 3 → Fin 3 := fun i => match i with | 0 => 2 | 1 => 1 | 2 => 0
    have hsurj : Function.Surjective p := fun j => ⟨p j, by fin_cases j <;> rfl⟩
    exact (sameOrbit_map_iff (Equiv.refl (Flag e)) p
      (s₁ := Finset.univ) (s₂ := Finset.univ)
      (move₁ := M.move) (move₂ := fun i => M.move (p i))
      (by intro i; simp) hsurj (by intro i x; fin_cases i <;> rfl) a b).mp (M.connected a b)

theorem exists_dual {e n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    (h : ∃ M : FlagMap e, HasDegrees M d t) :
    ∃ M : FlagMap e, HasDegrees M t d := by
  rcases h with ⟨M, v, f, hv, hf, hvc, hfc⟩
  let p : Fin 3 → Fin 3 := fun i => match i with | 0 => 2 | 1 => 1 | 2 => 0
  have hsurj : Function.Surjective p := fun j => ⟨p j, by fin_cases j <;> rfl⟩
  refine ⟨dual M, f, v, ?_, ?_, hfc, hvc⟩
  · intro a b
    rw [hf a b]
    exact sameOrbit_map_iff (Equiv.refl (Flag e)) p
      (by intro i; fin_cases i <;> decide) hsurj (by intro i x; fin_cases i <;> rfl) a b
  · intro a b
    rw [hv a b]
    exact sameOrbit_map_iff (Equiv.refl (Flag e)) p
      (by intro i; fin_cases i <;> decide) hsurj (by intro i x; fin_cases i <;> rfl) a b

theorem hasDegrees_relabel {e n m : ℕ} {M : FlagMap e} {d : Fin n → ℕ} {t : Fin m → ℕ}
    (σ : Fin n ≃ Fin n) (τ : Fin m ≃ Fin m)
    (h : HasDegrees M d t) : HasDegrees M (d ∘ σ.symm) (t ∘ τ.symm) := by
  rcases h with ⟨v, f, hv, hf, hvc, hfc⟩
  refine ⟨σ ∘ v, τ ∘ f, ?_, ?_, ?_, ?_⟩
  · intro a b; simp [σ.injective.eq_iff, hv]
  · intro a b; simp [τ.injective.eq_iff, hf]
  · intro i
    have : {a | σ (v a) = i} = {a | v a = σ.symm i} := by ext a; simp [Equiv.eq_symm_apply]
    simp [this, hvc]
  · intro j
    have : {a | τ (f a) = j} = {a | f a = τ.symm j} := by ext a; simp [Equiv.eq_symm_apply]
    simp [this, hfc]

lemma perm_exists_fin_equiv {α : Type*} :
    ∀ {L₁ L₂ : List α}, L₁.Perm L₂ →
      ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₁[i.val] = L₂[(σ i).val] := by
  intro L₁ L₂ hp
  induction hp with
  | nil => exact ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ hperm ih =>
    rcases ih with ⟨σ, hσ⟩
    let τ : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) := {
      toFun := fun i => if h : i.val = 0 then ⟨0, by omega⟩ else ⟨(σ ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
      invFun := fun j => if h : j.val = 0 then ⟨0, by omega⟩ else ⟨(σ.symm ⟨j.val - 1, by omega⟩).val + 1, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val = 0
        · apply Fin.ext; simp [h]
        · apply Fin.ext; simp [h]; omega
      right_inv := fun j => by
        by_cases h : j.val = 0
        · apply Fin.ext; simp [h]
        · apply Fin.ext; simp [h]; omega
    }
    refine ⟨τ, fun i => ?_⟩
    have hi_lt : i.val < l₁.length + 1 := i.isLt
    by_cases h : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h
      have hτ0 : (τ i).val = 0 := by simp [τ, hi0]
      simp [h, hτ0]
    · have hi_ne : i ≠ ⟨0, by omega⟩ := fun he => h (congrArg Fin.val he)
      have hτ : (τ i).val = (σ ⟨i.val - 1, by omega⟩).val + 1 := by
        simp [τ, show i.val ≠ 0 from h]
        split_ifs with hz
        · exact absurd (congrArg Fin.val hz) h
        · rfl
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => exact absurd rfl h
      | succ k =>
        have hk : k < l₁.length := by simpa using hiv
        have hτk : (τ ⟨k + 1, hiv⟩).val = (σ ⟨k, hk⟩).val + 1 := hτ
        simp only [List.getElem_cons_succ, hτk]
        exact hσ ⟨k, hk⟩
  | @swap x y l =>
    let τ : Fin (l.length + 2) ≃ Fin (l.length + 2) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨τ, fun i => ?_⟩
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      have hτ0 : (τ ⟨0, hiv⟩).val = 1 := by simp [τ]
      simp only [hτ0]; rfl
    | succ k =>
      cases k with
      | zero =>
        have hτ1 : (τ ⟨1, hiv⟩).val = 0 := by simp [τ]
        simp only [hτ1]; rfl
      | succ k' =>
        have hne0 : (⟨k' + 2, hiv⟩ : Fin (l.length + 2)) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne1 : (⟨k' + 2, hiv⟩ : Fin (l.length + 2)) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hτi : (τ ⟨k' + 2, hiv⟩).val = k' + 2 := by
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        simp [hτi]
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨σ1, hσ1⟩
    rcases ih2 with ⟨σ2, hσ2⟩
    exact ⟨σ1.trans σ2, fun i => (hσ1 i).trans (hσ2 (σ1 i))⟩

theorem exists_of_perm {e n m : ℕ} {d₁ d₂ : Fin n → ℕ} {t₁ t₂ : Fin m → ℕ}
    (hd : (List.ofFn d₁).Perm (List.ofFn d₂)) (ht : (List.ofFn t₁).Perm (List.ofFn t₂))
    (h : ∃ M : FlagMap e, HasDegrees M d₁ t₁) :
    ∃ M : FlagMap e, HasDegrees M d₂ t₂ := by
  rcases h with ⟨M, hM⟩
  rcases perm_exists_fin_equiv hd with ⟨σ0, hσ0⟩
  rcases perm_exists_fin_equiv ht with ⟨τ0, hτ0⟩
  let σ : Fin n ≃ Fin n := (finCongr (List.length_ofFn (f := d₁)).symm).trans
    (σ0.trans (finCongr (List.length_ofFn (f := d₂))))
  let τ : Fin m ≃ Fin m := (finCongr (List.length_ofFn (f := t₁)).symm).trans
    (τ0.trans (finCongr (List.length_ofFn (f := t₂))))
  have hσ : ∀ i : Fin n, d₁ (σ.symm i) = d₂ i := by
    intro i
    have h0 := hσ0 (σ0.symm (finCongr (List.length_ofFn (f := d₂)).symm i))
    simp only [Equiv.apply_symm_apply, List.getElem_ofFn] at h0
    have hcast : σ.symm i = ⟨(σ0.symm (finCongr (List.length_ofFn (f := d₂)).symm i)).val, by
      have := (σ0.symm (finCongr (List.length_ofFn (f := d₂)).symm i)).isLt; simp at this; exact this⟩ := by
      apply Fin.ext; simp [σ]
    rw [hcast]; exact h0
  have hτ : ∀ j : Fin m, t₁ (τ.symm j) = t₂ j := by
    intro j
    have h0 := hτ0 (τ0.symm (finCongr (List.length_ofFn (f := t₂)).symm j))
    simp only [Equiv.apply_symm_apply, List.getElem_ofFn] at h0
    have hcast : τ.symm j = ⟨(τ0.symm (finCongr (List.length_ofFn (f := t₂)).symm j)).val, by
      have := (τ0.symm (finCongr (List.length_ofFn (f := t₂)).symm j)).isLt; simp at this; exact this⟩ := by
      apply Fin.ext; simp [τ]
    rw [hcast]; exact h0
  have hM' := hasDegrees_relabel σ τ hM
  refine ⟨M, ?_⟩
  have hdeq : d₁ ∘ σ.symm = d₂ := funext hσ
  have hteq : t₁ ∘ τ.symm = t₂ := funext hτ
  rwa [hdeq, hteq] at hM'

/-! ### 2. Fixed-face half-flag carrier `HFlag t` -/

/-- Cyclic successor on `Fin k` (safe for all `k > 0`, including `k = 1`). -/
def finNext {k : ℕ} (hk : 0 < k) (r : Fin k) : Fin k :=
  ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic predecessor on `Fin k` (safe for all `k > 0`, including `k = 1`). -/
def finPrev {k : ℕ} (hk : 0 < k) (r : Fin k) : Fin k :=
  ⟨(r.val + k - 1) % k, Nat.mod_lt _ hk⟩

@[simp] lemma finPrev_finNext {k : ℕ} (hk : 0 < k) (r : Fin k) :
    finPrev hk (finNext hk r) = r := by
  apply Fin.ext
  dsimp [finPrev, finNext]
  by_cases h : r.val + 1 < k
  · rw [Nat.mod_eq_of_lt h]
    have h1 : r.val + 1 + k - 1 = r.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  · have h1 : r.val + 1 = k := by omega
    rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    omega

@[simp] lemma finNext_finPrev {k : ℕ} (hk : 0 < k) (r : Fin k) :
    finNext hk (finPrev hk r) = r := by
  apply Fin.ext
  dsimp [finPrev, finNext]
  by_cases h : r.val = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    have h1 : k - 1 + 1 = k := by omega
    rw [h1, Nat.mod_self]
  · have h1 : r.val + k - 1 = (r.val - 1) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val - 1 < k)]
    have h2 : r.val - 1 + 1 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt r.isLt]

lemma finPrev_injective {k : ℕ} (hk : 0 < k) : Function.Injective (finPrev hk) :=
  Function.LeftInverse.injective (finNext_finPrev hk)

lemma finNext_injective {k : ℕ} (hk : 0 < k) : Function.Injective (finNext hk) :=
  Function.LeftInverse.injective (finPrev_finNext hk)

/-- A directed side of one of the `m` faces (also indexes the `2e` face corners!). -/
abbrev Side {m : ℕ} (t : Fin m → ℕ) := Σ j : Fin m, Fin (t j)

/-- A half-flag `(s, b)` on side `s`: `b = false` is the tail, `b = true` is the head. -/
abbrev HFlag {m : ℕ} (t : Fin m → ℕ) := Side t × Bool

/-- Move 0: walk along the side (`tail ↔ head`). -/
def hm0 {m : ℕ} {t : Fin m → ℕ} (x : HFlag t) : HFlag t := (x.1, !x.2)

/-- Move 1: turn around the corner inside the same face. -/
def hm1 {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (x : HFlag t) : HFlag t :=
  (⟨x.1.1, if x.2 then finNext (ht_pos x.1.1) x.1.2 else finPrev (ht_pos x.1.1) x.1.2⟩, !x.2)

/-- Corner of a flag: corner `(j, r)` consists of `{((j, r), true), ((j, r+1), false)}`. -/
def corner {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (x : HFlag t) : Side t :=
  if x.2 then x.1 else ⟨x.1.1, finPrev (ht_pos x.1.1) x.1.2⟩

lemma hm0_involutive {m : ℕ} {t : Fin m → ℕ} : Function.Involutive (@hm0 m t) := by
  intro ⟨s, b⟩; simp [hm0]

lemma hm0_ne {m : ℕ} {t : Fin m → ℕ} (x : HFlag t) : hm0 x ≠ x := by
  intro h; have := congrArg Prod.snd h; rcases x with ⟨s, b⟩; cases b <;> simp [hm0] at this

lemma hm1_involutive {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) :
    Function.Involutive (hm1 ht_pos) := by
  intro ⟨⟨j, r⟩, b⟩
  cases b
  · dsimp [hm1]; simp only [finNext_finPrev, Bool.not_not]
  · dsimp [hm1]; simp only [finPrev_finNext, Bool.not_not]

lemma hm1_ne {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (x : HFlag t) :
    hm1 ht_pos x ≠ x := by
  intro h; have := congrArg Prod.snd h; rcases x with ⟨s, b⟩; cases b <;> simp [hm1] at this

@[simp] lemma corner_hm1 {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (x : HFlag t) :
    corner ht_pos (hm1 ht_pos x) = corner ht_pos x := by
  rcases x with ⟨⟨j, r⟩, b⟩
  cases b
  · simp [corner, hm1]
  · dsimp [corner, hm1]; simp only [finPrev_finNext]

lemma corner_true {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (s : Side t) :
    corner ht_pos (s, true) = s := rfl

lemma corner_false {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (s : Side t) :
    corner ht_pos (s, false) = ⟨s.1, finPrev (ht_pos s.1) s.2⟩ := rfl

lemma corner_eq_iff {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (x y : HFlag t) :
    corner ht_pos x = corner ht_pos y ↔ x = y ∨ hm1 ht_pos x = y := by
  constructor
  · intro h
    rcases x with ⟨⟨j1, r1⟩, b1⟩
    rcases y with ⟨⟨j2, r2⟩, b2⟩
    cases b1 <;> cases b2 <;> simp only [corner, ite_true, ite_false] at h
    · left
      have hj : j1 = j2 := congrArg Sigma.fst h
      subst hj
      have hr : finPrev (ht_pos j1) r1 = finPrev (ht_pos j1) r2 :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hreq := finPrev_injective (ht_pos j1) hr
      rw [hreq]
    · right
      have hj : j1 = j2 := congrArg Sigma.fst h
      subst hj
      have hr : finPrev (ht_pos j1) r1 = r2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rw [← hr]; rfl
    · right
      have hj : j1 = j2 := congrArg Sigma.fst h
      subst hj
      have hr : r1 = finPrev (ht_pos j1) r2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hr2 : finNext (ht_pos j1) r1 = r2 := by rw [hr, finNext_finPrev]
      rw [← hr2]; rfl
    · left
      exact Prod.ext h rfl
  · rintro (rfl | rfl)
    · rfl
    · exact (corner_hm1 ht_pos x).symm

/-- Oriented boundary edge `b = (s, o)`:
    `o = true` traverses `s` from tail (`false`) to head (`true`),
    `o = false` traverses `s` from head (`true`) to tail (`false`). -/
def startFlag {m : ℕ} {t : Fin m → ℕ} (b : Side t × Bool) : HFlag t := (b.1, !b.2)
def endFlag   {m : ℕ} {t : Fin m → ℕ} (b : Side t × Bool) : HFlag t := (b.1, b.2)
def flipEdge  {m : ℕ} {t : Fin m → ℕ} (b : Side t × Bool) : Side t × Bool := (b.1, !b.2)

def edgeStart {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (b : Side t × Bool) : Side t :=
  corner ht_pos (startFlag b)

def edgeEnd {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (b : Side t × Bool) : Side t :=
  corner ht_pos (endFlag b)

@[simp] lemma edgeStart_flipEdge {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (b : Side t × Bool) : edgeStart ht_pos (flipEdge b) = edgeEnd ht_pos b := by
  rcases b with ⟨s, o⟩; simp [edgeStart, edgeEnd, startFlag, endFlag, flipEdge]

@[simp] lemma edgeEnd_flipEdge {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (b : Side t × Bool) : edgeEnd ht_pos (flipEdge b) = edgeStart ht_pos b := by
  rcases b with ⟨s, o⟩; simp [edgeStart, edgeEnd, startFlag, endFlag, flipEdge]

lemma edgeStart_true {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (s : Side t) :
    edgeStart ht_pos (s, true) = ⟨s.1, finPrev (ht_pos s.1) s.2⟩ := rfl

lemma edgeEnd_true {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (s : Side t) :
    edgeEnd ht_pos (s, true) = s := rfl

/-- Exact flip bit for gluing `b₁` to `b₂` (twisted = same direction, untwisted = opposite). -/
def glueFlip {m : ℕ} {t : Fin m → ℕ} (b₁ b₂ : Side t × Bool) (twisted : Bool) : Bool :=
  if twisted then xor b₁.2 b₂.2 else !(xor b₁.2 b₂.2)

lemma glueFlip_symm {m : ℕ} {t : Fin m → ℕ} (b₁ b₂ : Side t × Bool) (twisted : Bool) :
    glueFlip b₁ b₂ twisted = glueFlip b₂ b₁ twisted := by
  rcases b₁ with ⟨_, o1⟩; rcases b₂ with ⟨_, o2⟩
  cases o1 <;> cases o2 <;> cases twisted <;> rfl

lemma xor_end_glueFlip {m : ℕ} {t : Fin m → ℕ} (b₁ b₂ : Side t × Bool) (twisted : Bool) :
    xor b₁.2 (glueFlip b₁ b₂ twisted) = if twisted then b₂.2 else !b₂.2 := by
  rcases b₁ with ⟨_, o1⟩; rcases b₂ with ⟨_, o2⟩
  cases o1 <;> cases o2 <;> cases twisted <;> rfl

lemma xor_start_glueFlip {m : ℕ} {t : Fin m → ℕ} (b₁ b₂ : Side t × Bool) (twisted : Bool) :
    xor (!b₁.2) (glueFlip b₁ b₂ twisted) = if twisted then !b₂.2 else b₂.2 := by
  rcases b₁ with ⟨_, o1⟩; rcases b₂ with ⟨_, o2⟩
  cases o1 <;> cases o2 <;> cases twisted <;> rfl

/-! ### 3. Partial side-pairing and corner/face/global orbits -/

def glueMate {m : ℕ} {t : Fin m → ℕ} (mate : Side t → Option (Side t))
    (s₁ s₂ : Side t) (s : Side t) : Option (Side t) :=
  if s = s₁ then some s₂ else if s = s₂ then some s₁ else mate s

def glueFlipFn {m : ℕ} {t : Fin m → ℕ} (flip : Side t → Bool)
    (s₁ s₂ : Side t) (f : Bool) (s : Side t) : Bool :=
  if s = s₁ ∨ s = s₂ then f else flip s

/-- One corner-to-corner step induced by a glued edge (`m2`). -/
def CornerStep {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool) (a b : Side t) : Prop :=
  ∃ s s' b₀, mate s = some s' ∧ corner ht_pos (s, b₀) = a ∧
    corner ht_pos (s', xor b₀ (flip s)) = b

/-- Equivalence of corners under `⟨m1, m2⟩`. -/
def SameCornerOrbit {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool) (a b : Side t) : Prop :=
  Relation.ReflTransGen (CornerStep ht_pos mate flip) a b

/-- One corner-to-corner step induced by `m2` or `m0` (along a face boundary). -/
def AllStep {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool) (a b : Side t) : Prop :=
  CornerStep ht_pos mate flip a b ∨
  (a.1 = b.1 ∧ (∀ h : a.1 = b.1, b.2 = finNext (ht_pos b.1) (h ▸ a.2) ∨
    b.2 = finPrev (ht_pos b.1) (h ▸ a.2)))

/-- Global connectivity relation on corners (equivalent to `⟨m0, m1, m2⟩`-orbits on flags). -/
def SameAllOrbit {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool) (a b : Side t) : Prop :=
  Relation.ReflTransGen (AllStep ht_pos mate flip) a b

lemma cornerStep_symm {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    {mate : Side t → Option (Side t)} {flip : Side t → Bool}
    (hsym : ∀ s s', mate s = some s' → mate s' = some s)
    (hfsym : ∀ s s', mate s = some s' → flip s' = flip s)
    {a b : Side t} (h : CornerStep ht_pos mate flip a b) :
    CornerStep ht_pos mate flip b a := by
  rcases h with ⟨s, s', b₀, hm, ha, hb⟩
  refine ⟨s', s, xor b₀ (flip s), hsym s s' hm, hb, ?_⟩
  rw [hfsym s s' hm]
  have hx : xor (xor b₀ (flip s)) (flip s) = b₀ := by cases b₀ <;> cases (flip s) <;> rfl
  rw [hx, ha]

lemma sameCornerOrbit_symm {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    {mate : Side t → Option (Side t)} {flip : Side t → Bool}
    (hsym : ∀ s s', mate s = some s' → mate s' = some s)
    (hfsym : ∀ s s', mate s = some s' → flip s' = flip s)
    {a b : Side t} (h : SameCornerOrbit ht_pos mate flip a b) :
    SameCornerOrbit ht_pos mate flip b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    exact Relation.ReflTransGen.head (cornerStep_symm ht_pos hsym hfsym hxy) ih

lemma sameCornerOrbit_to_all {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    {mate : Side t → Option (Side t)} {flip : Side t → Bool}
    {a b : Side t} (h : SameCornerOrbit ht_pos mate flip a b) :
    SameAllOrbit ht_pos mate flip a b :=
  Relation.ReflTransGen.mono (fun _ _ hs => Or.inl hs) a b h

lemma sameAllOrbit_step_next {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool)
    (j : Fin m) (r : Fin (t j)) :
    SameAllOrbit ht_pos mate flip ⟨j, r⟩ ⟨j, finNext (ht_pos j) r⟩ :=
  Relation.ReflTransGen.single (Or.inr ⟨rfl, fun _ => Or.inl rfl⟩)

lemma sameAllOrbit_same_face {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool)
    (j : Fin m) (r₁ r₂ : Fin (t j)) :
    SameAllOrbit ht_pos mate flip ⟨j, r₁⟩ ⟨j, r₂⟩ := by
  have fromZero : ∀ k : ℕ, (hk : k < t j) →
      SameAllOrbit ht_pos mate flip ⟨j, ⟨0, ht_pos j⟩⟩ ⟨j, ⟨k, hk⟩⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hnext : finNext (ht_pos j) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        apply Fin.ext; dsimp [finNext]; exact Nat.mod_eq_of_lt hk
      have hstep := sameAllOrbit_step_next ht_pos mate flip j ⟨k, by omega⟩
      rw [hnext] at hstep
      exact Relation.ReflTransGen.trans ih' hstep
  have allStepSymm : ∀ a b, AllStep ht_pos mate flip a b →
      AllStep ht_pos mate flip b a → True := fun _ _ _ _ => trivial
  have h1 := fromZero r₁.val r₁.isLt
  have h2 := fromZero r₂.val r₂.isLt
  -- Prove r₁ -> 0 by walking finNext (t j - r₁.val) times!
  have toZero : ∀ d : ℕ, ∀ r : Fin (t j), (r.val + d) % t j = 0 →
      SameAllOrbit ht_pos mate flip ⟨j, r⟩ ⟨j, ⟨0, ht_pos j⟩⟩ := by
    intro d
    induction d with
    | zero =>
      intro r hr
      have : r = ⟨0, ht_pos j⟩ := Fin.ext (by
        rw [add_zero, Nat.mod_eq_of_lt r.isLt] at hr; exact hr)
      rw [this]; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro r hr
      have hstep := sameAllOrbit_step_next ht_pos mate flip j r
      have hmod : ((finNext (ht_pos j) r).val + d) % t j = 0 := by
        dsimp [finNext]
        rw [Nat.mod_add_mod]
        convert hr using 2; omega
      exact Relation.ReflTransGen.trans hstep (ih (finNext (ht_pos j) r) hmod)
  have h0 : SameAllOrbit ht_pos mate flip ⟨j, r₁⟩ ⟨j, ⟨0, ht_pos j⟩⟩ :=
    toZero (t j - r₁.val) r₁ (by
      have : r₁.val + (t j - r₁.val) = t j := by omega
      rw [this, Nat.mod_self])
  exact Relation.ReflTransGen.trans h0 h2

lemma glueMate_of_old {m : ℕ} {t : Fin m → ℕ} {mate : Side t → Option (Side t)}
    {s₁ s₂ s s' : Side t} (hu₁ : mate s₁ = none) (hu₂ : mate s₂ = none)
    (hm : mate s = some s') :
    glueMate mate s₁ s₂ s = some s' := by
  have hs1 : s ≠ s₁ := by intro h; subst h; rw [hu₁] at hm; cases hm
  have hs2 : s ≠ s₂ := by intro h; subst h; rw [hu₂] at hm; cases hm
  simp [glueMate, hs1, hs2, hm]

lemma glueFlipFn_of_old {m : ℕ} {t : Fin m → ℕ} {mate : Side t → Option (Side t)}
    {flip : Side t → Bool} {s₁ s₂ s s' : Side t} {f : Bool}
    (hu₁ : mate s₁ = none) (hu₂ : mate s₂ = none)
    (hm : mate s = some s') :
    glueFlipFn flip s₁ s₂ f s = flip s := by
  have hs1 : s ≠ s₁ := by intro h; subst h; rw [hu₁] at hm; cases hm
  have hs2 : s ≠ s₂ := by intro h; subst h; rw [hu₂] at hm; cases hm
  simp [glueFlipFn, hs1, hs2]

lemma cornerStep_mono_glue {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    {mate : Side t → Option (Side t)} {flip : Side t → Bool}
    {s₁ s₂ : Side t} {f : Bool}
    (hu₁ : mate s₁ = none) (hu₂ : mate s₂ = none)
    {a b : Side t} (h : CornerStep ht_pos mate flip a b) :
    CornerStep ht_pos (glueMate mate s₁ s₂) (glueFlipFn flip s₁ s₂ f) a b := by
  rcases h with ⟨s, s', b₀, hm, ha, hb⟩
  refine ⟨s, s', b₀, glueMate_of_old hu₁ hu₂ hm, ha, ?_⟩
  rw [glueFlipFn_of_old hu₁ hu₂ hm, hb]

lemma sameCornerOrbit_mono_glue {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    {mate : Side t → Option (Side t)} {flip : Side t → Bool}
    {s₁ s₂ : Side t} {f : Bool}
    (hu₁ : mate s₁ = none) (hu₂ : mate s₂ = none)
    {a b : Side t} (h : SameCornerOrbit ht_pos mate flip a b) :
    SameCornerOrbit ht_pos (glueMate mate s₁ s₂) (glueFlipFn flip s₁ s₂ f) a b :=
  Relation.ReflTransGen.mono (fun _ _ hs => cornerStep_mono_glue ht_pos hu₁ hu₂ hs) a b h

lemma sameAllOrbit_mono_glue {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    {mate : Side t → Option (Side t)} {flip : Side t → Bool}
    {s₁ s₂ : Side t} {f : Bool}
    (hu₁ : mate s₁ = none) (hu₂ : mate s₂ = none)
    {a b : Side t} (h : SameAllOrbit ht_pos mate flip a b) :
    SameAllOrbit ht_pos (glueMate mate s₁ s₂) (glueFlipFn flip s₁ s₂ f) a b :=
  Relation.ReflTransGen.mono (fun _ _ hs =>
    match hs with
    | Or.inl hc => Or.inl (cornerStep_mono_glue ht_pos hu₁ hu₂ hc)
    | Or.inr hf => Or.inr hf) a b h

lemma cornerStep_glue_start {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool)
    (b₁ b₂ : Side t × Bool) (twisted : Bool) :
    CornerStep ht_pos (glueMate mate b₁.1 b₂.1)
      (glueFlipFn flip b₁.1 b₂.1 (glueFlip b₁ b₂ twisted))
      (edgeStart ht_pos b₁) (if twisted then edgeStart ht_pos b₂ else edgeEnd ht_pos b₂) := by
  refine ⟨b₁.1, b₂.1, !b₁.2, by simp [glueMate], rfl, ?_⟩
  simp only [glueFlipFn, true_or, ↓reduceIte, xor_start_glueFlip]
  cases twisted <;> simp [edgeStart, edgeEnd, startFlag, endFlag]

lemma cornerStep_glue_end {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool)
    (b₁ b₂ : Side t × Bool) (twisted : Bool) :
    CornerStep ht_pos (glueMate mate b₁.1 b₂.1)
      (glueFlipFn flip b₁.1 b₂.1 (glueFlip b₁ b₂ twisted))
      (edgeEnd ht_pos b₁) (if twisted then edgeEnd ht_pos b₂ else edgeStart ht_pos b₂) := by
  refine ⟨b₁.1, b₂.1, b₁.2, by simp [glueMate], rfl, ?_⟩
  simp only [glueFlipFn, true_or, ↓reduceIte, xor_end_glueFlip]
  cases twisted <;> simp [edgeStart, edgeEnd, startFlag, endFlag]

lemma glueMate_symm_of_unused {m : ℕ} {t : Fin m → ℕ} {mate : Side t → Option (Side t)}
    {s₁ s₂ : Side t} (hu₁ : mate s₁ = none) (hu₂ : mate s₂ = none)
    (hsym : ∀ a b, mate a = some b → mate b = some a) :
    ∀ a b, glueMate mate s₁ s₂ a = some b → glueMate mate s₁ s₂ b = some a := by
  intro a b h
  by_cases ha1 : a = s₁
  · subst ha1; simp [glueMate] at h; subst h; simp [glueMate]
  · by_cases ha2 : a = s₂
    · subst ha2; simp [glueMate, ha1] at h; subst h; simp [glueMate]
    · simp only [glueMate, ha1, ha2, ↓reduceIte] at h
      have hb := hsym a b h
      have hb1 : b ≠ s₁ := by intro h'; subst h'; rw [hu₁] at hb; cases hb
      have hb2 : b ≠ s₂ := by intro h'; subst h'; rw [hu₂] at hb; cases hb
      simp [glueMate, hb1, hb2, hb]

lemma glueMate_irrefl {m : ℕ} {t : Fin m → ℕ} {mate : Side t → Option (Side t)}
    {s₁ s₂ : Side t} (hne : s₁ ≠ s₂) (hirr : ∀ a, mate a ≠ some a) :
    ∀ a, glueMate mate s₁ s₂ a ≠ some a := by
  intro a h
  by_cases ha1 : a = s₁
  · subst ha1; simp [glueMate] at h; exact hne h.symm
  · by_cases ha2 : a = s₂
    · subst ha2; simp [glueMate, ha1] at h; exact hne h
    · simp only [glueMate, ha1, ha2, ↓reduceIte] at h; exact hirr a h

lemma glueFlipFn_symm {m : ℕ} {t : Fin m → ℕ} {mate : Side t → Option (Side t)}
    {flip : Side t → Bool} {s₁ s₂ : Side t} {f : Bool}
    (hu₁ : mate s₁ = none) (hu₂ : mate s₂ = none)
    (hsym : ∀ a b, mate a = some b → mate b = some a)
    (hfsym : ∀ a b, mate a = some b → flip b = flip a) :
    ∀ a b, glueMate mate s₁ s₂ a = some b →
      glueFlipFn flip s₁ s₂ f b = glueFlipFn flip s₁ s₂ f a := by
  intro a b h
  by_cases ha1 : a = s₁
  · subst ha1; simp [glueMate] at h; subst h; simp [glueFlipFn]
  · by_cases ha2 : a = s₂
    · subst ha2; simp [glueMate, ha1] at h; subst h; simp [glueFlipFn]
    · simp only [glueMate, ha1, ha2, ↓reduceIte] at h
      have hb := hsym a b h
      have hb1 : b ≠ s₁ := by intro h'; subst h'; rw [hu₁] at hb; cases hb
      have hb2 : b ≠ s₂ := by intro h'; subst h'; rw [hu₂] at hb; cases hb
      simp [glueFlipFn, ha1, ha2, hb1, hb2, hfsym a b h]

lemma sameAllOrbit_symm {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    {mate : Side t → Option (Side t)} {flip : Side t → Bool}
    (hsym : ∀ s s', mate s = some s' → mate s' = some s)
    (hfsym : ∀ s s', mate s = some s' → flip s' = flip s)
    {a b : Side t} (h : SameAllOrbit ht_pos mate flip a b) :
    SameAllOrbit ht_pos mate flip b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ hxy ih =>
    have hrev : AllStep ht_pos mate flip v u := by
      rcases hxy with hc | ⟨hj, hr⟩
      · exact Or.inl (cornerStep_symm ht_pos hsym hfsym hc)
      · rcases u with ⟨ju, ru⟩; rcases v with ⟨jv, rv⟩
        dsimp at hj; subst hj
        rcases hr rfl with hn | hp
        · dsimp at hn
          exact Or.inr ⟨rfl, fun _ => Or.inr (by dsimp; rw [hn]; simp)⟩
        · dsimp at hp
          exact Or.inr ⟨rfl, fun _ => Or.inl (by dsimp; rw [hp]; simp)⟩
    exact Relation.ReflTransGen.head hrev ih

/-! ### 4. `OnlineState`, `Valid` invariant, and `toFlagMap` soundness -/

/-- Partial open polygon state on the fixed `2e` face sides `Side t`.
Every face in `usedFaces` has all sides either paired via `mate` or listed once in `boundary`.
Every corner in `usedFaces` belongs to a unique set in `closedVerts ++ openVerts`. -/
structure OnlineState {m : ℕ} (t : Fin m → ℕ) where
  usedFaces   : Finset (Fin m)
  mate        : Side t → Option (Side t)
  flip        : Side t → Bool
  boundary    : List (Side t × Bool)
  openVerts   : List (Finset (Side t))
  closedVerts : List (Finset (Side t))

/-- Exact invariant guaranteeing soundness of all Online operations and `toFlagMap`. -/
structure OnlineState.Valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) : Prop where
  len_eq : S.openVerts.length = S.boundary.length
  mate_symm : ∀ s s', S.mate s = some s' → S.mate s' = some s
  mate_irrefl : ∀ s, S.mate s ≠ some s
  flip_symm : ∀ s s', S.mate s = some s' → S.flip s' = S.flip s
  used_partition : ∀ s : Side t,
    s.1 ∈ S.usedFaces ↔ (S.mate s).isSome ∨ s ∈ S.boundary.map Prod.fst
  boundary_nodup : (S.boundary.map Prod.fst).Nodup
  boundary_unmated : ∀ s ∈ S.boundary.map Prod.fst, S.mate s = none
  verts_nonempty : ∀ C ∈ S.closedVerts ++ S.openVerts, C.Nonempty
  verts_disjoint : (S.closedVerts ++ S.openVerts).Pairwise Disjoint
  verts_cover : ∀ c : Side t, c.1 ∈ S.usedFaces ↔ ∃ C ∈ S.closedVerts ++ S.openVerts, c ∈ C
  boundary_corners : ∀ k : Fin S.boundary.length,
    edgeStart ht_pos (S.boundary[k]) ∈ S.openVerts[k.val]'(by omega) ∧
    edgeEnd ht_pos (S.boundary[k]) ∈ S.openVerts[(k.val + 1) % S.boundary.length]'(by
      have := k.isLt; rw [len_eq]; exact Nat.mod_lt _ (by omega))
  m2_respects : ∀ C ∈ S.closedVerts ++ S.openVerts, ∀ s s', S.mate s = some s' →
    ∀ b, corner ht_pos (s, b) ∈ C → corner ht_pos (s', xor b (S.flip s)) ∈ C
  verts_orbit : ∀ C ∈ S.closedVerts ++ S.openVerts, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
    SameCornerOrbit ht_pos S.mate S.flip c₁ c₂
  used_connected : ∀ c₁ c₂ : Side t, c₁.1 ∈ S.usedFaces → c₂.1 ∈ S.usedFaces →
    SameAllOrbit ht_pos S.mate S.flip c₁ c₂

lemma corner_orbit_implies_flag_orbit {e m : ℕ} {t : Fin m → ℕ}
    (ht_pos : ∀ j, 0 < t j) (mate : Side t → Option (Side t)) (flip : Side t → Bool)
    (move : Fin 3 → Flag e → Flag e) (φ : HFlag t ≃ Flag e)
    (hm1 : ∀ x, φ (hm1 ht_pos x) = move 1 (φ x))
    (hm2 : ∀ s s' b, mate s = some s' →
      φ (s', xor b (flip s)) = move 2 (φ (s, b)))
    {c₁ c₂ : Side t} (hc : SameCornerOrbit ht_pos mate flip c₁ c₂) :
    ∀ x y : HFlag t, corner ht_pos x = c₁ → corner ht_pos y = c₂ →
      SameOrbit move {1, 2} (φ x) (φ y) := by
  have hflag : ∀ x y : HFlag t, corner ht_pos x = corner ht_pos y →
      SameOrbit move {1, 2} (φ x) (φ y) := by
    intro x y h
    rcases (corner_eq_iff ht_pos x y).mp h with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨1, by simp, (hm1 x).symm⟩
  induction hc with
  | refl => exact fun x y hx hy => hflag x y (hx.trans hy.symm)
  | @tail b c _ hstep ih =>
    intro x y hx hy
    rcases hstep with ⟨s, s', b₀, hms, hsb, hsc⟩
    have h1 := ih x (s, b₀) hx hsb
    have h2 : SameOrbit move {1, 2} (φ (s, b₀)) (φ (s', xor b₀ (flip s))) :=
      Relation.ReflTransGen.single ⟨2, by simp, (hm2 s s' b₀ hms).symm⟩
    have h3 := hflag (s', xor b₀ (flip s)) y (hsc.trans hy.symm)
    exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h3)

lemma all_orbit_implies_flag_orbit {e m : ℕ} {t : Fin m → ℕ}
    (ht_pos : ∀ j, 0 < t j) (mate : Side t → Option (Side t)) (flip : Side t → Bool)
    (move : Fin 3 → Flag e → Flag e) (φ : HFlag t ≃ Flag e)
    (hm0 : ∀ x, φ (hm0 x) = move 0 (φ x))
    (hm1 : ∀ x, φ (hm1 ht_pos x) = move 1 (φ x))
    (hm2 : ∀ s s' b, mate s = some s' →
      φ (s', xor b (flip s)) = move 2 (φ (s, b)))
    {c₁ c₂ : Side t} (hc : SameAllOrbit ht_pos mate flip c₁ c₂) :
    ∀ x y : HFlag t, corner ht_pos x = c₁ → corner ht_pos y = c₂ →
      SameOrbit move Finset.univ (φ x) (φ y) := by
  have hflag : ∀ x y : HFlag t, corner ht_pos x = corner ht_pos y →
      SameOrbit move Finset.univ (φ x) (φ y) := by
    intro x y h
    rcases (corner_eq_iff ht_pos x y).mp h with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨1, by simp, (hm1 x).symm⟩
  induction hc with
  | refl => exact fun x y hx hy => hflag x y (hx.trans hy.symm)
  | @tail b c _ hstep ih =>
    intro x y hx hy
    rcases hstep with hc | ⟨hj, hr⟩
    · rcases hc with ⟨s, s', b₀, hms, hsb, hsc⟩
      have h1 := ih x (s, b₀) hx hsb
      have h2 : SameOrbit move Finset.univ (φ (s, b₀)) (φ (s', xor b₀ (flip s))) :=
        Relation.ReflTransGen.single ⟨2, by simp, (hm2 s s' b₀ hms).symm⟩
      have h3 := hflag (s', xor b₀ (flip s)) y (hsc.trans hy.symm)
      exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h3)
    · rcases b with ⟨jb, rb⟩
      rcases c with ⟨jc, rc⟩
      dsimp at hj
      subst hj
      rcases hr rfl with hn | hp
      · dsimp at hn
        have h1 := ih x (⟨jb, finNext (ht_pos jb) rb⟩, false) hx (by simp [corner])
        have h2 : SameOrbit move Finset.univ
            (φ (⟨jb, finNext (ht_pos jb) rb⟩, false))
            (φ (⟨jb, finNext (ht_pos jb) rb⟩, true)) :=
          Relation.ReflTransGen.single ⟨0, by simp, (hm0 _).symm⟩
        have h3 := hflag (⟨jb, finNext (ht_pos jb) rb⟩, true) y (by
          rw [hy]; simp only [corner, ite_true]; rw [hn])
        exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h3)
      · dsimp at hp
        have h1 := ih x (⟨jb, rb⟩, true) hx (by simp [corner])
        have h2 : SameOrbit move Finset.univ
            (φ (⟨jb, rb⟩, true)) (φ (⟨jb, rb⟩, false)) :=
          Relation.ReflTransGen.single ⟨0, by simp, (hm0 _).symm⟩
        have h3 := hflag (⟨jb, rb⟩, false) y (by
          rw [hy]; change (⟨jb, finPrev (ht_pos jb) rb⟩ : Side t) = ⟨jb, rc⟩; rw [hp])
        exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h3)

/-- Helper: `ncard` of flags whose corner lies in `C : Finset (Side t)` is `2 * C.card`. -/
lemma ncard_corner_mem {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (C : Finset (Side t)) :
    {x : HFlag t | corner ht_pos x ∈ C}.ncard = 2 * C.card := by
  let f : C × Bool → HFlag t := fun ⟨⟨c, _⟩, b⟩ =>
    if b then (c, true) else (⟨c.1, finNext (ht_pos c.1) c.2⟩, false)
  have hfinj : Function.Injective f := by
    rintro ⟨⟨⟨j1, r1⟩, h1⟩, b1⟩ ⟨⟨⟨j2, r2⟩, h2⟩, b2⟩ heq
    cases b1 <;> cases b2 <;> simp only [f, ite_true, ite_false] at heq
    · have hb := (Prod.mk.inj heq).1
      have hj : j1 = j2 := congrArg Sigma.fst hb
      subst hj
      have hr := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
      have hreq := finNext_injective (ht_pos j1) hr
      subst hreq; rfl
    · simp at heq
    · simp at heq
    · have hb := (Prod.mk.inj heq).1
      have hj : j1 = j2 := congrArg Sigma.fst hb
      subst hj
      have hr : r1 = r2 := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
      subst hr; rfl
  have hrange : Set.range f = {x : HFlag t | corner ht_pos x ∈ C} := by
    ext ⟨⟨j, r⟩, b⟩
    constructor
    · rintro ⟨⟨⟨c, hc⟩, b'⟩, h⟩
      cases b' <;> simp only [f, ite_true, ite_false] at h
      · rw [← h]; simpa [corner] using hc
      · rw [← h]; simpa [corner] using hc
    · intro h
      cases b
      · refine ⟨⟨⟨⟨j, finPrev (ht_pos j) r⟩, by simpa [corner] using h⟩, false⟩, ?_⟩
        simp [f]
      · exact ⟨⟨⟨⟨j, r⟩, by simpa [corner] using h⟩, true⟩, rfl⟩
  rw [← hrange, Set.ncard_range_of_injective hfinj]
  simp [Nat.card_eq_fintype_card, mul_comm]

/-- Helper: `ncard` of flags in face `j` is `2 * t j`. -/
lemma ncard_face_eq {m : ℕ} {t : Fin m → ℕ} (j : Fin m) :
    {x : HFlag t | x.1.1 = j}.ncard = 2 * t j := by
  let f : Fin (t j) × Bool → HFlag t := fun ⟨r, b⟩ => (⟨j, r⟩, b)
  have hfinj : Function.Injective f := by
    rintro ⟨r1, b1⟩ ⟨r2, b2⟩ h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    have hr : r1 = r2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    exact Prod.ext hr h2
  have hrange : Set.range f = {x : HFlag t | x.1.1 = j} := by
    ext ⟨⟨j', r⟩, b⟩
    constructor
    · rintro ⟨⟨r', b'⟩, h⟩
      have h1 := (Prod.mk.inj h).1
      exact (congrArg Sigma.fst h1).symm
    · intro h; dsimp at h; subst h; exact ⟨⟨r, b⟩, rfl⟩
  rw [← hrange, Set.ncard_range_of_injective hfinj]
  simp [Nat.card_eq_fintype_card, mul_comm]

lemma pairwise_disjoint_getElem_eq {α : Type*} {L : List (Finset α)} (hdisj : L.Pairwise Disjoint)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) {x : α} (hxi : x ∈ L[i]) (hxj : x ∈ L[j]) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj i j hi hj hlt) hxi hxj
  · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj j i hj hi hgt) hxj hxi

lemma pairwise_disjoint_mem_eq {α : Type*} {L : List (Finset α)} (hdisj : L.Pairwise Disjoint)
    {C₁ C₂ : Finset α} (h1 : C₁ ∈ L) (h2 : C₂ ∈ L) {x : α} (hx1 : x ∈ C₁) (hx2 : x ∈ C₂) :
    C₁ = C₂ := by
  rcases List.getElem_of_mem h1 with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem h2 with ⟨j, hj, rfl⟩
  have hij := pairwise_disjoint_getElem_eq hdisj hi hj hx1 hx2
  subst hij; rfl

/-- MAIN SOUNDNESS THEOREM (Theorem 1): Any valid closed `OnlineState` yields a genuine
    `FlagMap e` realizing vertex degrees `S.closedVerts.map Finset.card` and face degrees `t`! -/
theorem OnlineState.toFlagMap {e m : ℕ} {t : Fin m → ℕ}
    (ht_pos : ∀ j, 0 < t j) (ht_sum : ∑ j, t j = 2 * e)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hb : S.boundary = []) (hused : S.usedFaces = Finset.univ) :
    ∃ M : FlagMap e, HasDegrees M (fun i : Fin S.closedVerts.length => (S.closedVerts[i]).card) t := by
  have hopen : S.openVerts = [] := List.eq_nil_of_length_eq_zero (by rw [hS.len_eq, hb]; rfl)
  have hall_verts : S.closedVerts ++ S.openVerts = S.closedVerts := by rw [hopen, List.append_nil]
  have htotal : ∀ s : Side t, ∃ s', S.mate s = some s' := by
    intro s
    have h := (hS.used_partition s).mp (by rw [hused]; exact Finset.mem_univ _)
    simp [hb] at h
    exact Option.isSome_iff_exists.mp h
  let hmove : Fin 3 → HFlag t → HFlag t := fun i x =>
    match i with
    | 0 => hm0 x
    | 1 => hm1 ht_pos x
    | 2 => match S.mate x.1 with
           | some s' => (s', xor x.2 (S.flip x.1))
           | none => x
  have hcard : Fintype.card (HFlag t) = 4 * e := by
    simp only [HFlag, Side, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
      Fintype.card_bool, ht_sum]
    ring
  let φ : HFlag t ≃ Flag e := Fintype.equivFinOfCardEq hcard
  let mv : Fin 3 → Flag e → Flag e := fun i a => φ (hmove i (φ.symm a))
  have hm2_apply : ∀ s s' b, S.mate s = some s' →
      hmove 2 (s, b) = (s', xor b (S.flip s)) := by
    intro s s' b hm; simp [hmove, hm]
  have hmv0 : ∀ x, φ (hm0 x) = mv 0 (φ x) := fun x => by simp [mv, hmove]
  have hmv1 : ∀ x, φ (hm1 ht_pos x) = mv 1 (φ x) := fun x => by simp [mv, hmove]
  have hmv2 : ∀ s s' b, S.mate s = some s' → φ (s', xor b (S.flip s)) = mv 2 (φ (s, b)) :=
    fun s s' b hm => by simp [mv, hmove, hm]
  let M : FlagMap e := {
    move := mv
    involutive := fun i a => by
      have hi : ∀ x : HFlag t, hmove i (hmove i x) = x := by
        intro ⟨s, b⟩
        fin_cases i
        · exact hm0_involutive (s, b)
        · exact hm1_involutive ht_pos (s, b)
        · rcases htotal s with ⟨s', hm⟩
          rw [hm2_apply s s' b hm, hm2_apply s' s _ (hS.mate_symm s s' hm),
              hS.flip_symm s s' hm]
          have : xor (xor b (S.flip s)) (S.flip s) = b := by cases b <;> cases (S.flip s) <;> rfl
          rw [this]
      simp [mv, hi]
    noFixedPoint := fun i a h => by
      have hx : hmove i (φ.symm a) = φ.symm a := φ.injective (by simpa [mv] using h)
      rcases hx' : φ.symm a with ⟨s, b⟩
      rw [hx'] at hx
      fin_cases i
      · exact hm0_ne (s, b) hx
      · exact hm1_ne ht_pos (s, b) hx
      · rcases htotal s with ⟨s', hm⟩
        rw [hm2_apply s s' b hm] at hx
        exact hS.mate_irrefl s (by
          have hs' : s' = s := (Prod.mk.inj hx).1
          rw [hm, hs'])
    commute := fun a => by
      change φ (hmove 0 (φ.symm (φ (hmove 2 (φ.symm a))))) =
        φ (hmove 2 (φ.symm (φ (hmove 0 (φ.symm a)))))
      congr 1
      simp only [Equiv.symm_apply_apply]
      rcases φ.symm a with ⟨s, b⟩
      rcases htotal s with ⟨s', hm⟩
      change hm0 (hmove 2 (s, b)) = hmove 2 (hm0 (s, b))
      rw [hm2_apply s s' b hm, show hm0 (s, b) = (s, !b) from rfl, hm2_apply s s' (!b) hm]
      simp only [hm0]
      congr 1; cases b <;> cases (S.flip s) <;> rfl
    edgeOrbitSizeFour := fun a h => by
      have hx : hmove 0 (hmove 2 (φ.symm a)) = φ.symm a := φ.injective (by simpa [mv] using h)
      rcases hpa : φ.symm a with ⟨s, b⟩
      rw [hpa] at hx
      rcases htotal s with ⟨s', hm⟩
      rw [hm2_apply s s' b hm] at hx
      exact hS.mate_irrefl s (by
        have hs' : s' = s := (Prod.mk.inj hx).1
        rw [hm, hs'])
    connected := fun a b => by
      have hall := hS.used_connected (corner ht_pos (φ.symm a)) (corner ht_pos (φ.symm b))
        (by rw [hused]; exact Finset.mem_univ _) (by rw [hused]; exact Finset.mem_univ _)
      have hconn := all_orbit_implies_flag_orbit ht_pos S.mate S.flip mv φ hmv0 hmv1 hmv2
        hall (φ.symm a) (φ.symm b) rfl rfl
      simpa using hconn
  }
  have hcov : ∀ c : Side t, ∃ i : Fin S.closedVerts.length, c ∈ S.closedVerts[i.val] := by
    intro c
    have h := (hS.verts_cover c).mp (by rw [hused]; exact Finset.mem_univ _)
    rw [hall_verts] at h
    rcases h with ⟨C, hC, hc⟩
    rcases List.getElem_of_mem hC with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, hc⟩
  let vertex : Flag e → Fin S.closedVerts.length := fun a =>
    Classical.choose (hcov (corner ht_pos (φ.symm a)))
  have hv_mem : ∀ a : Flag e, corner ht_pos (φ.symm a) ∈ S.closedVerts[(vertex a).val] :=
    fun a => Classical.choose_spec (hcov (corner ht_pos (φ.symm a)))
  have hv_eq_iff : ∀ a (i : Fin S.closedVerts.length),
      vertex a = i ↔ corner ht_pos (φ.symm a) ∈ S.closedVerts[i.val] := by
    intro a i
    constructor
    · rintro rfl; exact hv_mem a
    · intro h
      have hdisj : S.closedVerts.Pairwise Disjoint := hall_verts ▸ hS.verts_disjoint
      exact Fin.ext (pairwise_disjoint_getElem_eq hdisj (vertex a).isLt i.isLt (hv_mem a) h)
  let face : Flag e → Fin m := fun a => (φ.symm a).1.1
  refine ⟨M, vertex, face, ?_, ?_, ?_, ?_⟩
  · intro a b
    constructor
    · intro hab
      have hCmem : S.closedVerts[(vertex a).val] ∈ S.closedVerts ++ S.openVerts := by
        rw [hall_verts]; exact List.getElem_mem _
      have ha : corner ht_pos (φ.symm a) ∈ S.closedVerts[(vertex a).val] := hv_mem a
      have hb' : corner ht_pos (φ.symm b) ∈ S.closedVerts[(vertex a).val] :=
        (hv_eq_iff b (vertex a)).mp hab.symm
      have horb := hS.verts_orbit _ hCmem _ ha _ hb'
      have hf := corner_orbit_implies_flag_orbit ht_pos S.mate S.flip mv φ hmv1 hmv2
        horb (φ.symm a) (φ.symm b) rfl rfl
      simpa using hf
    · intro hab
      induction hab with
      | refl => rfl
      | @tail x y _ hstep ih =>
        rw [ih]
        rcases hstep with ⟨k, hk, rfl⟩
        have hk' : k = 1 ∨ k = 2 := by simpa using hk
        rcases hk' with rfl | rfl
        · symm; rw [hv_eq_iff]
          simpa [M, mv, hmove] using hv_mem x
        · symm; rw [hv_eq_iff]
          rcases hx : φ.symm x with ⟨s, b0⟩
          rcases htotal s with ⟨s', hm⟩
          have hmem : S.closedVerts[(vertex x).val] ∈ S.closedVerts ++ S.openVerts := by
            rw [hall_verts]; exact List.getElem_mem _
          have hres := hS.m2_respects _ hmem s s' hm b0 (by simpa [hx] using hv_mem x)
          simpa [M, mv, hmove, hx, hm] using hres
  · intro a b
    constructor
    · intro hab
      have hface_step : ∀ (j : Fin m) (r : Fin (t j)),
          SameOrbit M.move {0, 1} (φ (⟨j, r⟩, false)) (φ (⟨j, finNext (ht_pos j) r⟩, false)) := by
        intro j r
        have h0 : SameOrbit M.move {0, 1} (φ (⟨j, r⟩, false)) (φ (⟨j, r⟩, true)) :=
          Relation.ReflTransGen.single ⟨0, by simp, (hmv0 _).symm⟩
        have h1 : SameOrbit M.move {0, 1} (φ (⟨j, r⟩, true)) (φ (⟨j, finNext (ht_pos j) r⟩, false)) :=
          Relation.ReflTransGen.single ⟨1, by simp, (hmv1 _).symm⟩
        exact Relation.ReflTransGen.trans h0 h1
      have hto_zero : ∀ (j : Fin m) (d : ℕ) (r : Fin (t j)), (r.val + d) % t j = 0 →
          SameOrbit M.move {0, 1} (φ (⟨j, r⟩, false)) (φ (⟨j, ⟨0, ht_pos j⟩⟩, false)) := by
        intro j d
        induction d with
        | zero =>
          intro r hr
          have : r = ⟨0, ht_pos j⟩ := Fin.ext (by
            rw [add_zero, Nat.mod_eq_of_lt r.isLt] at hr; exact hr)
          rw [this]; exact Relation.ReflTransGen.refl
        | succ d ih =>
          intro r hr
          have hmod : ((finNext (ht_pos j) r).val + d) % t j = 0 := by
            dsimp [finNext]; rw [Nat.mod_add_mod]; convert hr using 2; omega
          exact Relation.ReflTransGen.trans (hface_step j r) (ih (finNext (ht_pos j) r) hmod)
      have hfrom_zero : ∀ (j : Fin m) (k : ℕ) (hk : k < t j),
          SameOrbit M.move {0, 1} (φ (⟨j, ⟨0, ht_pos j⟩⟩, false)) (φ (⟨j, ⟨k, hk⟩⟩, false)) := by
        intro j k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hk
          have hnext : finNext (ht_pos j) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
            Fin.ext (by dsimp [finNext]; exact Nat.mod_eq_of_lt hk)
          have hst := hface_step j ⟨k, by omega⟩
          rw [hnext] at hst
          exact Relation.ReflTransGen.trans (ih (by omega)) hst
      have hsame_false : ∀ (j : Fin m) (r₁ r₂ : Fin (t j)),
          SameOrbit M.move {0, 1} (φ (⟨j, r₁⟩, false)) (φ (⟨j, r₂⟩, false)) := fun j r₁ r₂ =>
        Relation.ReflTransGen.trans
          (hto_zero j (t j - r₁.val) r₁ (by
            have : r₁.val + (t j - r₁.val) = t j := by omega
            rw [this, Nat.mod_self]))
          (hfrom_zero j r₂.val r₂.isLt)
      have hnorm : ∀ (j : Fin m) (r : Fin (t j)) (bl : Bool),
          SameOrbit M.move {0, 1} (φ (⟨j, r⟩, bl)) (φ (⟨j, r⟩, false)) ∧
          SameOrbit M.move {0, 1} (φ (⟨j, r⟩, false)) (φ (⟨j, r⟩, bl)) := by
        intro j r bl
        cases bl
        · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        · exact ⟨Relation.ReflTransGen.single ⟨0, by simp, (hmv0 _).symm⟩,
                 Relation.ReflTransGen.single ⟨0, by simp, (hmv0 _).symm⟩⟩
      rcases ha : φ.symm a with ⟨⟨ja, ra⟩, ba⟩
      rcases hb' : φ.symm b with ⟨⟨jb, rb⟩, bb⟩
      have hj : ja = jb := by simpa [face, ha, hb'] using hab
      subst hj
      have h1 := (hnorm ja ra ba).1
      have h2 := hsame_false ja ra rb
      have h3 := (hnorm ja rb bb).2
      have htot := Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h3)
      rw [← ha, ← hb', Equiv.apply_symm_apply, Equiv.apply_symm_apply] at htot
      exact htot
    · intro hab
      induction hab with
      | refl => rfl
      | @tail x y _ hstep ih =>
        rw [ih]
        rcases hstep with ⟨k, hk, rfl⟩
        have hk' : k = 0 ∨ k = 1 := by simpa using hk
        rcases hk' with rfl | rfl
        · simp [face, M, mv, hmove, hm0]
        · simp [face, M, mv, hmove, hm1]
  · intro i
    have hset : {a : Flag e | vertex a = i} =
        φ '' {x : HFlag t | corner ht_pos x ∈ S.closedVerts[i.val]} := by
      ext a
      constructor
      · intro h
        exact ⟨φ.symm a, (hv_eq_iff a i).mp h, by simp⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hv_eq_iff (φ x) i).mpr (by simpa using hx)
    rw [hset, Set.ncard_image_of_injective _ φ.injective, ncard_corner_mem]
    rfl
  · intro j
    have hset : {a : Flag e | face a = j} = φ '' {x : HFlag t | x.1.1 = j} := by
      ext a
      constructor
      · intro h; exact ⟨φ.symm a, h, by simp⟩
      · rintro ⟨x, hx, rfl⟩; simpa [face] using hx
    rw [hset, Set.ncard_image_of_injective _ φ.injective, ncard_face_eq]

/-- Convenience wrapper: convert any closed `OnlineState` whose vertex card list
    is a permutation of `List.ofFn d` directly into `∃ M, HasDegrees M d t`. -/
theorem OnlineState.toFlagMap_perm {e n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    (ht_pos : ∀ j, 0 < t j) (ht_sum : ∑ j, t j = 2 * e)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hb : S.boundary = []) (hused : S.usedFaces = Finset.univ)
    (hperm : (S.closedVerts.map Finset.card).Perm (List.ofFn d)) :
    ∃ M : FlagMap e, HasDegrees M d t := by
  have hlen : S.closedVerts.length = n := by
    have := hperm.length_eq
    simpa using this
  let d' : Fin n → ℕ := fun i => (S.closedVerts[i.val]'(by omega)).card
  have hd'_eq : List.ofFn d' = S.closedVerts.map Finset.card := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2; simp [d']
  have hbase := S.toFlagMap ht_pos ht_sum hS hb hused
  have hbase' : ∃ M : FlagMap e, HasDegrees M d' t := by
    rcases hbase with ⟨M, v, f, hv, hf, hvc, hfc⟩
    refine ⟨M, fun a => (v a).cast hlen, f, ?_, hf, ?_, hfc⟩
    · intro a b; simp [hv]
    · intro i
      have : {a | (v a).cast hlen = i} = {a | v a = i.cast hlen.symm} := by
        ext a; simp [Fin.ext_iff]
      rw [this, hvc]; rfl
  exact exists_of_perm (hd'_eq ▸ hperm) (List.Perm.refl _) hbase'

/-! ### 5. Shared helpers for all Online operations -/

lemma orbit_union_of_link {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    {mate : Side t → Option (Side t)} {flip : Side t → Bool}
    (hsym : ∀ s s', mate s = some s' → mate s' = some s)
    (hfsym : ∀ s s', mate s = some s' → flip s' = flip s)
    {A B : Finset (Side t)} {a b : Side t}
    (hA : ∀ x ∈ A, ∀ y ∈ A, SameCornerOrbit ht_pos mate flip x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, SameCornerOrbit ht_pos mate flip x y)
    (ha : a ∈ A) (hb : b ∈ B) (hab : SameCornerOrbit ht_pos mate flip a b) :
    ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, SameCornerOrbit ht_pos mate flip x y := by
  have hba := sameCornerOrbit_symm ht_pos hsym hfsym hab
  intro x hx y hy
  simp only [Finset.mem_union] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hA x hx y hy
  · exact Relation.ReflTransGen.trans (hA x hx a ha)
      (Relation.ReflTransGen.trans hab (hB b hb y hy))
  · exact Relation.ReflTransGen.trans (hB x hx b hb)
      (Relation.ReflTransGen.trans hba (hA a ha y hy))
  · exact hB x hx y hy

lemma m2_respects_glue {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (b₁ b₂ : Side t × Bool) (twisted : Bool)
    (hu₁ : S.mate b₁.1 = none) (hu₂ : S.mate b₂.1 = none)
    (L' : List (Finset (Side t)))
    (hdisj' : L'.Pairwise Disjoint)
    (hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C')
    (hlink_start : ∀ C' ∈ L',
      edgeStart ht_pos b₁ ∈ C' ↔ (if twisted then edgeStart ht_pos b₂ else edgeEnd ht_pos b₂) ∈ C')
    (hlink_end : ∀ C' ∈ L',
      edgeEnd ht_pos b₁ ∈ C' ↔ (if twisted then edgeEnd ht_pos b₂ else edgeStart ht_pos b₂) ∈ C') :
    ∀ C' ∈ L', ∀ s s', glueMate S.mate b₁.1 b₂.1 s = some s' →
      ∀ b, corner ht_pos (s, b) ∈ C' →
        corner ht_pos (s', xor b (glueFlipFn S.flip b₁.1 b₂.1 (glueFlip b₁ b₂ twisted) s)) ∈ C' := by
  let f := glueFlip b₁ b₂ twisted
  intro C' hC' s s' hm b hmem
  by_cases hs1 : s = b₁.1
  · subst hs1
    simp only [glueMate, ↓reduceIte, Option.some.injEq] at hm
    subst hm
    simp only [glueFlipFn, true_or, ↓reduceIte]
    by_cases hb : b = b₁.2
    · subst hb
      have h1 : edgeEnd ht_pos b₁ ∈ C' := by simpa [edgeEnd, endFlag] using hmem
      have h2 := (hlink_end C' hC').mp h1
      rw [xor_end_glueFlip]
      cases twisted <;> simpa [edgeStart, edgeEnd, startFlag, endFlag] using h2
    · have hb' : b = !b₁.2 := by cases b <;> cases h1b : b₁.2 <;> simp_all
      subst hb'
      have h1 : edgeStart ht_pos b₁ ∈ C' := by simpa [edgeStart, startFlag] using hmem
      have h2 := (hlink_start C' hC').mp h1
      rw [xor_start_glueFlip]
      cases twisted <;> simpa [edgeStart, edgeEnd, startFlag, endFlag] using h2
  · by_cases hs2 : s = b₂.1
    · subst hs2
      simp only [glueMate, hs1, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [glueFlipFn, or_true, ↓reduceIte]
      rw [show glueFlip b₁ b₂ twisted = glueFlip b₂ b₁ twisted from glueFlip_symm b₁ b₂ twisted]
      by_cases hb : b = b₂.2
      · subst hb
        rw [xor_end_glueFlip]
        cases twisted
        · have h2 : edgeEnd ht_pos b₂ ∈ C' := by simpa [edgeEnd, endFlag] using hmem
          have h1 := (hlink_start C' hC').mpr (by simpa using h2)
          simpa [edgeStart, startFlag] using h1
        · have h2 : edgeEnd ht_pos b₂ ∈ C' := by simpa [edgeEnd, endFlag] using hmem
          have h1 := (hlink_end C' hC').mpr (by simpa using h2)
          simpa [edgeEnd, endFlag] using h1
      · have hb' : b = !b₂.2 := by cases b <;> cases h2b : b₂.2 <;> simp_all
        subst hb'
        rw [xor_start_glueFlip]
        cases twisted
        · have h2 : edgeStart ht_pos b₂ ∈ C' := by simpa [edgeStart, startFlag] using hmem
          have h1 := (hlink_end C' hC').mpr (by simpa using h2)
          simpa [edgeEnd, endFlag] using h1
        · have h2 : edgeStart ht_pos b₂ ∈ C' := by simpa [edgeStart, startFlag] using hmem
          have h1 := (hlink_start C' hC').mpr (by simpa using h2)
          simpa [edgeStart, startFlag] using h1
    · simp only [glueMate, hs1, hs2, ↓reduceIte] at hm
      simp only [glueFlipFn, hs1, hs2, or_self, ↓reduceIte]
      have hs_used : (corner ht_pos (s, b)).1 ∈ S.usedFaces := by
        have : s.1 ∈ S.usedFaces := (hS.used_partition s).mpr (Or.inl (by simp [hm]))
        have hcf : (corner ht_pos (s, b)).1 = s.1 := by cases b <;> simp [corner]
        rw [hcf]; exact this
      rcases (hS.verts_cover _).mp hs_used with ⟨C, hC, hcC⟩
      rcases hsub C hC with ⟨C'', hC'', hCC''⟩
      have heq : C'' = C' := pairwise_disjoint_mem_eq hdisj' hC'' hC' (hCC'' hcC) hmem
      subst heq
      exact hCC'' (hS.m2_respects C hC s s' hm b hcC)

lemma pairwise_disjoint_of_append {α : Type*} {L₁ L₂ : List (Finset α)}
    (h : (L₁ ++ L₂).Pairwise Disjoint) : (L₂ ++ L₁).Pairwise Disjoint :=
  h.perm List.perm_append_comm (fun h' => h'.symm)

lemma pairwise_disjoint_merge_head {α : Type*} [DecidableEq α]
    {A B : Finset α} {rest : List (Finset α)}
    (h : (A :: B :: rest).Pairwise Disjoint) :
    ((A ∪ B) :: rest).Pairwise Disjoint := by
  rw [List.pairwise_cons] at h ⊢
  rcases h with ⟨hA, hBrest⟩
  rw [List.pairwise_cons] at hBrest
  rcases hBrest with ⟨hB, hrest⟩
  refine ⟨?_, hrest⟩
  intro C hC
  exact Finset.disjoint_union_left.mpr
    ⟨hA C (List.mem_cons_of_mem _ hC), hB C hC⟩

lemma pairwise_disjoint_merge_three {α : Type*} [DecidableEq α]
    {A B C : Finset α} {rest : List (Finset α)}
    (h : (A :: B :: C :: rest).Pairwise Disjoint) :
    ((A ∪ B ∪ C) :: rest).Pairwise Disjoint :=
  pairwise_disjoint_merge_head (by
    rw [List.pairwise_cons] at h ⊢
    rcases h with ⟨hA, hBC⟩
    rw [List.pairwise_cons] at hBC
    rcases hBC with ⟨hB, hCrest⟩
    rw [List.pairwise_cons] at hCrest
    rcases hCrest with ⟨hC, hrest⟩
    refine ⟨?_, List.pairwise_cons.mpr ⟨hC, hrest⟩⟩
    intro X hX
    simp only [List.mem_cons] at hX
    rcases hX with rfl | hXr
    · exact Finset.disjoint_union_left.mpr ⟨hA X (by simp), hB X (by simp)⟩
    · exact Finset.disjoint_union_left.mpr ⟨hA X (by simp [hXr]), hB X (by simp [hXr])⟩)

lemma mem_of_getElem_eq_head_tail {α : Type*} {L : List α} {x : α} (h : x ∈ L) :
    ∃ k : Fin L.length, L[k.val] = x := by
  rcases List.getElem_of_mem h with ⟨i, hi, heq⟩
  exact ⟨⟨i, hi⟩, heq⟩

lemma used_partition_glue_internal {m : ℕ} {t : Fin m → ℕ}
    (S : OnlineState t) (ht_pos : ∀ j, 0 < t j) (hS : S.Valid ht_pos)
    (b₁ b₂ : Side t × Bool) (b_rem : List (Side t × Bool))
    (hperm : (b₁.1 :: b₂.1 :: b_rem.map Prod.fst).Perm (S.boundary.map Prod.fst)) :
    ∀ s : Side t,
      s.1 ∈ S.usedFaces ↔ (glueMate S.mate b₁.1 b₂.1 s).isSome ∨ s ∈ b_rem.map Prod.fst := by
  intro s
  rw [hS.used_partition s]
  by_cases h1 : s = b₁.1
  · subst h1
    have hmem : b₁.1 ∈ S.boundary.map Prod.fst := hperm.subset (by simp)
    have hused1 : b₁.1.1 ∈ S.usedFaces := (hS.used_partition b₁.1).mpr (Or.inr hmem)
    rw [← hS.used_partition b₁.1]
    simp [glueMate, hused1]
  · by_cases h2 : s = b₂.1
    · subst h2
      have hmem : b₂.1 ∈ S.boundary.map Prod.fst := hperm.subset (by simp)
      have hused2 : b₂.1.1 ∈ S.usedFaces := (hS.used_partition b₂.1).mpr (Or.inr hmem)
      rw [← hS.used_partition b₂.1]
      simp [glueMate, h1, hused2]
    · simp only [glueMate, h1, h2, ↓reduceIte]
      have : s ∈ S.boundary.map Prod.fst ↔ s ∈ b_rem.map Prod.fst := by
        rw [← hperm.mem_iff]; simp [h1, h2]
      rw [this]

lemma boundary_unmated_glue_internal {m : ℕ} {t : Fin m → ℕ}
    (S : OnlineState t) (ht_pos : ∀ j, 0 < t j) (hS : S.Valid ht_pos)
    (b₁ b₂ : Side t × Bool) (b_rem : List (Side t × Bool))
    (hperm : (b₁.1 :: b₂.1 :: b_rem.map Prod.fst).Perm (S.boundary.map Prod.fst)) :
    ∀ s ∈ b_rem.map Prod.fst, glueMate S.mate b₁.1 b₂.1 s = none := by
  have hnd : (b₁.1 :: b₂.1 :: b_rem.map Prod.fst).Nodup := hperm.nodup_iff.mpr hS.boundary_nodup
  rw [List.nodup_cons] at hnd
  rcases hnd with ⟨h1not, hnd2⟩
  rw [List.nodup_cons] at hnd2
  rcases hnd2 with ⟨h2not, _⟩
  intro s hs
  have hs1 : s ≠ b₁.1 := fun h => h1not (h ▸ List.mem_cons_of_mem _ hs)
  have hs2 : s ≠ b₂.1 := fun h => h2not (h ▸ hs)
  have hmem : s ∈ S.boundary.map Prod.fst := hperm.subset (by simp [hs])
  simp [glueMate, hs1, hs2, hS.boundary_unmated s hmem]

/-! ### 6. The Online Operations (`INIT`, `ROTATE`, `FOLD`, `CROSS_ADJ`, `CROSS_NONADJ`, `CLOSE_T`, `CLOSE_U`, `ATTACH`, `ATTACH_MONOGON`) -/

/-- `INIT j`: Start an open polygon consisting of the single face `j`. -/
def initState {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (j : Fin m) : OnlineState t where
  usedFaces   := {j}
  mate        := fun _ => none
  flip        := fun _ => false
  boundary    := List.ofFn (fun r : Fin (t j) => (⟨j, r⟩, true))
  openVerts   := List.ofFn (fun r : Fin (t j) => {⟨j, finPrev (ht_pos j) r⟩})
  closedVerts := []

lemma initState_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (j : Fin m) :
    (initState ht_pos j).Valid ht_pos where
  len_eq := by simp [initState]
  mate_symm := by simp [initState]
  mate_irrefl := by simp [initState]
  flip_symm := by simp [initState]
  used_partition := by
    intro ⟨j', r⟩
    simp only [initState, Finset.mem_singleton, Option.isSome_none, Bool.false_eq_true, false_or,
      List.mem_map, List.mem_ofFn]
    constructor
    · rintro rfl; exact ⟨(⟨j', r⟩, true), ⟨r, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r', rfl⟩, h⟩; exact (congrArg Sigma.fst h).symm
  boundary_nodup := by
    simp only [initState, List.map_ofFn]
    apply List.nodup_ofFn.mpr
    intro r1 r2 h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  boundary_unmated := by simp [initState]
  verts_nonempty := by
    intro C hC; simp only [initState, List.nil_append, List.mem_ofFn] at hC
    rcases hC with ⟨r, rfl⟩; exact Finset.singleton_nonempty _
  verts_disjoint := by
    simp only [initState, List.nil_append]
    rw [List.pairwise_iff_getElem]
    intro i k hi hk hik
    simp only [List.length_ofFn] at hi hk
    simp only [List.getElem_ofFn, Finset.disjoint_singleton]
    intro heq
    have hr := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hval := congrArg Fin.val (finPrev_injective (ht_pos j) hr)
    dsimp at hval; omega
  verts_cover := by
    intro ⟨j', r⟩
    simp only [initState, Finset.mem_singleton, List.nil_append, List.mem_ofFn]
    constructor
    · rintro rfl
      refine ⟨{⟨j', r⟩}, ⟨finNext (ht_pos j') r, by simp⟩, Finset.mem_singleton_self _⟩
    · rintro ⟨C, ⟨r', rfl⟩, h⟩
      simp only [Finset.mem_singleton] at h
      exact congrArg Sigma.fst h
  boundary_corners := by
    intro k
    have hk : k.val < t j := by simpa [initState] using k.isLt
    let mkB : Fin (t j) → Side t × Bool := fun r => (⟨j, r⟩, true)
    let mkV : Fin (t j) → Finset (Side t) := fun r => {⟨j, finPrev (ht_pos j) r⟩}
    have h1 : (initState ht_pos j).boundary[k.val] = mkB ⟨k.val, hk⟩ := by
      simp [initState, mkB]
    have h2 : (initState ht_pos j).openVerts[k.val]'(by simp [initState]; exact hk) = mkV ⟨k.val, hk⟩ := by
      simp [initState, mkV]
    have h3 : (initState ht_pos j).openVerts[(k.val + 1) % (initState ht_pos j).boundary.length]'(by
        simp [initState]; exact Nat.mod_lt _ (ht_pos j)) =
        mkV ⟨(k.val + 1) % t j, Nat.mod_lt _ (ht_pos j)⟩ := by
      simp [initState, mkV]
    constructor
    · change edgeStart ht_pos (initState ht_pos j).boundary[k.val] ∈
        (initState ht_pos j).openVerts[k.val]'(by simp [initState]; exact hk)
      rw [h1, h2]; exact Finset.mem_singleton_self _
    · change edgeEnd ht_pos (initState ht_pos j).boundary[k.val] ∈
        (initState ht_pos j).openVerts[(k.val + 1) % (initState ht_pos j).boundary.length]'(by
          simp [initState]; exact Nat.mod_lt _ (ht_pos j))
      rw [h1, h3]
      apply Finset.mem_singleton.mpr
      change (⟨j, ⟨k.val, hk⟩⟩ : Side t) = ⟨j, finPrev (ht_pos j) (finNext (ht_pos j) ⟨k.val, hk⟩)⟩
      exact congrArg (Sigma.mk j) (finPrev_finNext (ht_pos j) ⟨k.val, hk⟩).symm
  m2_respects := by simp [initState]
  verts_orbit := by
    intro C hC c₁ h1 c₂ h2
    simp only [initState, List.nil_append, List.mem_ofFn] at hC
    rcases hC with ⟨r, rfl⟩
    simp only [Finset.mem_singleton] at h1 h2
    rw [h1, h2]; exact Relation.ReflTransGen.refl
  used_connected := by
    intro ⟨j1, r1⟩ ⟨j2, r2⟩ h1 h2
    simp only [initState, Finset.mem_singleton] at h1 h2
    have hj1 : j1 = j := h1
    have hj2 : j2 = j := h2
    have hjj : j1 = j2 := hj1.trans hj2.symm
    subst hjj
    exact sameAllOrbit_same_face ht_pos _ _ j1 r1 r2

@[simp] lemma initState_usedFaces {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (j : Fin m) :
    (initState ht_pos j).usedFaces = {j} := rfl

@[simp] lemma initState_boundary_len {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (j : Fin m) :
    (initState ht_pos j).boundary.length = t j := by simp [initState]

@[simp] lemma initState_openCards {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (j : Fin m) :
    (initState ht_pos j).openVerts.map Finset.card = List.replicate (t j) 1 := by
  simp [initState, List.map_ofFn]
  apply List.ext_getElem <;> simp

@[simp] lemma initState_closedCards {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (j : Fin m) :
    (initState ht_pos j).closedVerts.map Finset.card = [] := rfl

/-- `ROTATE 1`: Cyclically shift `boundary` and `openVerts` left by 1 step. -/
def rotateOne {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t) : OnlineState t :=
  match S.boundary, S.openVerts with
  | b :: bs, v :: vs => { S with boundary := bs ++ [b], openVerts := vs ++ [v] }
  | _, _ => S

lemma rotateOne_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) : (rotateOne S).Valid ht_pos := by
  rcases hb : S.boundary with _ | ⟨b, bs⟩
  · simpa [rotateOne, hb] using hS
  · rcases hv : S.openVerts with _ | ⟨v, vs⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have hlen : vs.length = bs.length := by have := hS.len_eq; rw [hb, hv] at this; simpa using this
      have hpermB : ((bs ++ [b]).map Prod.fst).Perm (S.boundary.map Prod.fst) := by
        rw [hb, List.map_append]; simpa using List.perm_append_comm (l₁ := bs.map Prod.fst) (l₂ := [b.1])
      have hpermV : (S.closedVerts ++ (vs ++ [v])).Perm (S.closedVerts ++ S.openVerts) := by
        rw [hv]; exact List.Perm.append_left _ (by simpa using List.perm_append_comm (l₁ := vs) (l₂ := [v]))
      refine {
        len_eq := by simp [rotateOne, hb, hv, hlen]
        mate_symm := by simpa [rotateOne, hb, hv] using hS.mate_symm
        mate_irrefl := by simpa [rotateOne, hb, hv] using hS.mate_irrefl
        flip_symm := by simpa [rotateOne, hb, hv] using hS.flip_symm
        used_partition := fun s => by
          simp only [rotateOne, hb, hv]
          rw [hS.used_partition s, ← hpermB.mem_iff]
        boundary_nodup := by
          simp only [rotateOne, hb, hv]
          exact hpermB.nodup_iff.mpr hS.boundary_nodup
        boundary_unmated := fun s hs => by
          simp only [rotateOne, hb, hv] at hs ⊢
          exact hS.boundary_unmated s (hpermB.subset hs)
        verts_nonempty := fun C hC => by
          simp only [rotateOne, hb, hv] at hC
          exact hS.verts_nonempty C (hpermV.subset hC)
        verts_disjoint := by
          simp only [rotateOne, hb, hv]
          exact hS.verts_disjoint.perm hpermV.symm (fun h => h.symm)
        verts_cover := fun c => by
          simp only [rotateOne, hb, hv]
          rw [hS.verts_cover c]
          exact ⟨fun ⟨C, hC, hc⟩ => ⟨C, hpermV.symm.subset hC, hc⟩,
                 fun ⟨C, hC, hc⟩ => ⟨C, hpermV.subset hC, hc⟩⟩
        boundary_corners := by
          intro k
          have hk : k.val < bs.length + 1 := by simpa [rotateOne, hb, hv] using k.isLt
          have hbc := hS.boundary_corners
          unfold rotateOne; simp only [hb, hv] at k ⊢
          have hk_b : k.val < (bs ++ [b]).length := by simp; omega
          have hk_v : k.val < (vs ++ [v]).length := by simp [hlen]; omega
          have hk_m : (k.val + 1) % (bs ++ [b]).length < (vs ++ [v]).length := by
            have := Nat.mod_lt (k.val + 1) (show 0 < (bs ++ [b]).length by simp)
            simp only [List.length_append, List.length_singleton] at this ⊢; omega
          by_cases hlt : k.val < bs.length
          · have h1 := hbc ⟨k.val + 1, by rw [hb]; simp; omega⟩
            simp only [hb, hv, List.getElem_cons_succ, List.length_cons] at h1
            constructor
            · change edgeStart ht_pos ((bs ++ [b])[k.val]'hk_b) ∈ (vs ++ [v])[k.val]'hk_v
              rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
              exact h1.1
            · change edgeEnd ht_pos ((bs ++ [b])[k.val]'hk_b) ∈
                (vs ++ [v])[(k.val + 1) % (bs ++ [b]).length]'hk_m
              rw [List.getElem_append_left hlt]
              by_cases hlt2 : k.val + 1 < bs.length
              · have hm1 : (k.val + 1) % (bs ++ [b]).length = k.val + 1 :=
                  Nat.mod_eq_of_lt (by simp; omega)
                have hm2 : (k.val + 1 + 1) % (bs.length + 1) = k.val + 2 :=
                  Nat.mod_eq_of_lt (by omega)
                have h2 : edgeEnd ht_pos bs[k.val] ∈ vs[k.val + 1]'(by omega) := by
                  simpa [hm2] using h1.2
                simp only [hm1, List.getElem_append_left (by omega : k.val + 1 < vs.length)]
                exact h2
              · have heq : k.val + 1 = bs.length := by omega
                have hm1 : (k.val + 1) % (bs ++ [b]).length = vs.length := by
                  rw [heq, Nat.mod_eq_of_lt (by simp), hlen]
                have hm2 : (k.val + 1 + 1) % (bs.length + 1) = 0 := by
                  have : k.val + 1 + 1 = bs.length + 1 := by omega
                  rw [this, Nat.mod_self]
                have h2 : edgeEnd ht_pos bs[k.val] ∈ v := by
                  simpa [hm2] using h1.2
                simp only [hm1, List.getElem_append_right (le_refl vs.length), Nat.sub_self,
                  List.getElem_cons_zero]
                exact h2
          · have heq : k.val = bs.length := by omega
            have h0 := hbc ⟨0, by rw [hb]; simp⟩
            simp only [hb, hv, List.getElem_cons_zero, List.length_cons] at h0
            have hbe : (bs ++ [b])[k.val]'hk_b = b := by
              simp only [heq, List.getElem_append_right (le_refl bs.length), Nat.sub_self,
                List.getElem_cons_zero]
            constructor
            · change edgeStart ht_pos ((bs ++ [b])[k.val]'hk_b) ∈ (vs ++ [v])[k.val]'hk_v
              have hve : (vs ++ [v])[k.val]'hk_v = v := by
                simp only [heq, ← hlen, List.getElem_append_right (le_refl vs.length), Nat.sub_self,
                  List.getElem_cons_zero]
              rw [hbe, hve]; exact h0.1
            · change edgeEnd ht_pos ((bs ++ [b])[k.val]'hk_b) ∈
                (vs ++ [v])[(k.val + 1) % (bs ++ [b]).length]'hk_m
              have hm1 : (k.val + 1) % (bs ++ [b]).length = 0 := by
                have : k.val + 1 = (bs ++ [b]).length := by simp [heq]
                rw [this, Nat.mod_self]
              rw [hbe]; simp only [hm1]
              by_cases hbs : bs.length = 0
              · have hvs : vs.length = 0 := by omega
                have h2 : edgeEnd ht_pos b ∈ v := by simpa [hbs] using h0.2
                have hvsnil : vs = [] := List.eq_nil_of_length_eq_zero hvs
                simpa [hvsnil] using h2
              · have hvs : 0 < vs.length := by omega
                rw [List.getElem_append_left hvs]
                have hm3 : (0 + 1) % (bs.length + 1) = 1 := Nat.mod_eq_of_lt (by omega)
                simpa [hm3] using h0.2
        m2_respects := fun C hC s s' hm bl hc => by
          have hC' : C ∈ S.closedVerts ++ (vs ++ [v]) := by simpa [rotateOne, hb, hv] using hC
          have hm' : S.mate s = some s' := by simpa [rotateOne, hb, hv] using hm
          simpa [rotateOne, hb, hv] using hS.m2_respects C (hpermV.subset hC') s s' hm' bl hc
        verts_orbit := fun C hC c₁ h1 c₂ h2 => by
          simp only [rotateOne, hb, hv] at hC ⊢
          exact hS.verts_orbit C (hpermV.subset hC) c₁ h1 c₂ h2
        used_connected := by simpa [rotateOne, hb, hv] using hS.used_connected
      }

/-- `ROTATE k`: Cyclically shift `boundary` and `openVerts` left by `k` steps. -/
def rotateN {m : ℕ} {t : Fin m → ℕ} (k : ℕ) (S : OnlineState t) : OnlineState t :=
  rotateOne^[k] S

lemma rotateN_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (k : ℕ) (S : OnlineState t) (hS : S.Valid ht_pos) : (rotateN k S).Valid ht_pos := by
  induction k generalizing S with
  | zero => exact hS
  | succ k ih => exact ih (rotateOne S) (rotateOne_valid ht_pos S hS)

lemma rotateOne_usedFaces {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t) :
    (rotateOne S).usedFaces = S.usedFaces := by
  unfold rotateOne; cases S.boundary <;> cases S.openVerts <;> rfl

lemma rotateOne_closedVerts {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t) :
    (rotateOne S).closedVerts = S.closedVerts := by
  unfold rotateOne; cases S.boundary <;> cases S.openVerts <;> rfl

lemma rotateOne_boundary_len {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t)
    (hlen : S.openVerts.length = S.boundary.length) :
    (rotateOne S).boundary.length = S.boundary.length := by
  unfold rotateOne
  cases hb : S.boundary <;> cases hv : S.openVerts <;> simp_all

lemma rotateOne_openCards {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t) :
    (rotateOne S).openVerts.map Finset.card =
      match S.boundary, S.openVerts with
      | _ :: _, v :: vs => vs.map Finset.card ++ [v.card]
      | _, _ => S.openVerts.map Finset.card := by
  unfold rotateOne; cases hb : S.boundary <;> cases hv : S.openVerts <;> simp [hb, hv]

/-- `FOLD`: Glue `boundary[0]` and `boundary[1]` untwisted (`L ≥ 3`), sealing `openVerts[1]`. -/
def foldZero {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t) : OnlineState t :=
  match S.boundary, S.openVerts with
  | b0 :: b1 :: brest, v0 :: v1 :: v2 :: vrest =>
    { usedFaces   := S.usedFaces
      mate        := glueMate S.mate b0.1 b1.1
      flip        := glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 false)
      boundary    := brest
      openVerts   := (v0 ∪ v2) :: vrest
      closedVerts := v1 :: S.closedVerts }
  | _, _ => S

lemma foldZero_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) (hL : 3 ≤ S.boundary.length) :
    (foldZero S).Valid ht_pos := by
  rcases hb : S.boundary with _ | ⟨b0, _ | ⟨b1, brest⟩⟩
  · rw [hb] at hL; simp at hL
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vrest⟩⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have h0 : [] = brest := by have := hS.len_eq; rw [hb, hv] at this; simpa using this
      rw [hb, ← h0] at hL; simp at hL
    · have hlen : vrest.length + 1 = brest.length := by
        have := hS.len_eq; rw [hb, hv] at this; simp only [List.length_cons] at this; omega
      have hbrest_pos : 0 < brest.length := by rw [hb] at hL; simp at hL; omega
      have hfold : foldZero S =
          { usedFaces   := S.usedFaces
            mate        := glueMate S.mate b0.1 b1.1
            flip        := glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 false)
            boundary    := brest
            openVerts   := (v0 ∪ v2) :: vrest
            closedVerts := v1 :: S.closedVerts } := by simp [foldZero, hb, hv]
      rw [hfold]
      have hnd := hS.boundary_nodup; rw [hb] at hnd
      have hb01 : b0.1 ≠ b1.1 := by
        intro heq; simp only [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (by simp [heq])
      have hu0 : S.mate b0.1 = none := hS.boundary_unmated b0.1 (by rw [hb]; simp)
      have hu1 : S.mate b1.1 = none := hS.boundary_unmated b1.1 (by rw [hb]; simp)
      have hbc := hS.boundary_corners
      have hb0c : edgeStart ht_pos b0 ∈ v0 ∧ edgeEnd ht_pos b0 ∈ v1 := by
        have h0 := hbc ⟨0, by rw [hb]; simp⟩
        simp only [hb, hv, List.getElem_cons_zero, List.length_cons] at h0
        have hm : 1 % (brest.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hm] using h0
      have hb1c : edgeStart ht_pos b1 ∈ v1 ∧ edgeEnd ht_pos b1 ∈ v2 := by
        have h1 := hbc ⟨1, by rw [hb]; simp⟩
        simp only [hb, hv, List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons] at h1
        have hm : 2 % (brest.length + 2) = 2 := Nat.mod_eq_of_lt (by omega)
        simpa [hm] using h1
      let L' := (v1 :: S.closedVerts) ++ ((v0 ∪ v2) :: vrest)
      have hperm0 : (S.closedVerts ++ S.openVerts).Perm (v0 :: v2 :: v1 :: (S.closedVerts ++ vrest)) := by
        rw [hv]
        refine (List.perm_append_comm).trans ?_
        simp only [List.cons_append]
        have p1 : (v1 :: v2 :: (vrest ++ S.closedVerts)).Perm (v2 :: v1 :: (S.closedVerts ++ vrest)) :=
          (List.Perm.swap v2 v1 _).trans (List.Perm.cons _ (List.Perm.cons _ List.perm_append_comm))
        exact List.Perm.cons v0 p1
      have hdisj' : L'.Pairwise Disjoint := by
        have hD := hS.verts_disjoint.perm hperm0 (fun h => h.symm)
        have hD' := pairwise_disjoint_merge_head hD
        have hp' : ((v0 ∪ v2) :: v1 :: (S.closedVerts ++ vrest)).Perm L' := by
          dsimp [L']
          refine (List.Perm.swap v1 (v0 ∪ v2) _).trans ?_
          exact List.Perm.cons v1 List.perm_middle.symm
        exact hD'.perm hp' (fun h => h.symm)
      have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' := by
        intro C hC
        have hC' := hperm0.subset hC
        simp only [List.mem_cons] at hC'
        rcases hC' with h0 | h2 | h1 | hrest
        · rw [h0]; exact ⟨v0 ∪ v2, by dsimp [L']; simp, Finset.subset_union_left⟩
        · rw [h2]; exact ⟨v0 ∪ v2, by dsimp [L']; simp, Finset.subset_union_right⟩
        · rw [h1]; exact ⟨v1, by dsimp [L']; simp, Finset.Subset.rfl⟩
        · simp only [List.mem_append] at hrest
          rcases hrest with hc | hr
          · exact ⟨C, by dsimp [L']; simp [hc], Finset.Subset.rfl⟩
          · exact ⟨C, by dsimp [L']; simp [hr], Finset.Subset.rfl⟩
      have hmate_s := glueMate_symm_of_unused hu0 hu1 hS.mate_symm
      have hflip_s := glueFlipFn_symm hu0 hu1 hS.mate_symm hS.flip_symm (f := glueFlip b0 b1 false)
      have hlink_start : ∀ C' ∈ L', edgeStart ht_pos b0 ∈ C' ↔ edgeEnd ht_pos b1 ∈ C' := by
        intro C' hC'
        constructor
        · intro h
          rw [pairwise_disjoint_mem_eq hdisj' hC' (show v0 ∪ v2 ∈ L' by dsimp [L']; simp) h
                (Finset.mem_union_left _ hb0c.1)]
          exact Finset.mem_union_right _ hb1c.2
        · intro h
          rw [pairwise_disjoint_mem_eq hdisj' hC' (show v0 ∪ v2 ∈ L' by dsimp [L']; simp) h
                (Finset.mem_union_right _ hb1c.2)]
          exact Finset.mem_union_left _ hb0c.1
      have hlink_end : ∀ C' ∈ L', edgeEnd ht_pos b0 ∈ C' ↔ edgeStart ht_pos b1 ∈ C' := by
        intro C' hC'
        constructor
        · intro h
          rw [pairwise_disjoint_mem_eq hdisj' hC' (show v1 ∈ L' by dsimp [L']; simp) h hb0c.2]
          exact hb1c.1
        · intro h
          rw [pairwise_disjoint_mem_eq hdisj' hC' (show v1 ∈ L' by dsimp [L']; simp) h hb1c.1]
          exact hb0c.2
      refine {
        len_eq := by simp [hlen]
        mate_symm := hmate_s
        mate_irrefl := glueMate_irrefl hb01 hS.mate_irrefl
        flip_symm := hflip_s
        used_partition := used_partition_glue_internal S ht_pos hS b0 b1 brest (by rw [hb]; simp)
        boundary_nodup := by
          simp only [List.map_cons, List.nodup_cons] at hnd
          exact hnd.2.2
        boundary_unmated := boundary_unmated_glue_internal S ht_pos hS b0 b1 brest (by rw [hb]; simp)
        verts_nonempty := by
          intro C' hC'
          have hC'' : C' ∈ L' := hC'
          dsimp [L'] at hC''; simp only [List.mem_append, List.mem_cons] at hC''
          rcases hC'' with h1 | hc | h02 | hr
          · rw [h1]; exact hS.verts_nonempty v1 (by rw [hv]; simp)
          · exact hS.verts_nonempty C' (by simp [hc])
          · rw [h02]; exact (hS.verts_nonempty v0 (by rw [hv]; simp)).mono Finset.subset_union_left
          · exact hS.verts_nonempty C' (by rw [hv]; simp [hr])
        verts_disjoint := hdisj'
        verts_cover := fun c => by
          rw [hS.verts_cover c]
          constructor
          · rintro ⟨C, hC, hc⟩
            rcases hsub C hC with ⟨C', hC', hCC'⟩
            exact ⟨C', hC', hCC' hc⟩
          · rintro ⟨C', hC', hc⟩
            have hC'' : C' ∈ L' := hC'; dsimp [L'] at hC''
            simp only [List.mem_append, List.mem_cons] at hC''
            rcases hC'' with h1 | hcl | h02 | hvr
            · rw [h1] at hc; exact ⟨v1, by rw [hv]; simp, hc⟩
            · exact ⟨C', by simp [hcl], hc⟩
            · rw [h02] at hc
              rcases Finset.mem_union.mp hc with h0 | h2
              · exact ⟨v0, by rw [hv]; simp, h0⟩
              · exact ⟨v2, by rw [hv]; simp, h2⟩
            · exact ⟨C', by rw [hv]; simp [hvr], hc⟩
        boundary_corners := by
          intro k
          have hkt : k.val < brest.length := k.isLt
          have horig := hbc ⟨k.val + 2, by rw [hb]; simp⟩
          simp only [hb, hv, List.getElem_cons_succ, List.length_cons] at horig
          have hstart : edgeStart ht_pos brest[k.val] ∈ ((v0 ∪ v2) :: vrest)[k.val]'(by simp; omega) := by
            rcases k with ⟨kv, hkv⟩
            cases kv with
            | zero =>
              have h1 : edgeStart ht_pos brest[0] ∈ v2 := by simpa using horig.1
              simp [Finset.mem_union_right _ h1]
            | succ k' =>
              have h1 : edgeStart ht_pos brest[k' + 1] ∈ vrest[k']'(by dsimp at hkv; omega) := by
                simpa using horig.1
              exact h1
          have hend : edgeEnd ht_pos brest[k.val] ∈
              ((v0 ∪ v2) :: vrest)[(k.val + 1) % brest.length]'(by
                have := Nat.mod_lt (k.val + 1) hbrest_pos; simp; omega) := by
            by_cases hlast : k.val + 1 < brest.length
            · have hm1 : (k.val + 1) % brest.length = k.val + 1 := Nat.mod_eq_of_lt hlast
              have hm2 : (k.val + 2 + 1) % (brest.length + 2) = k.val + 3 :=
                Nat.mod_eq_of_lt (by omega)
              have h2 : edgeEnd ht_pos brest[k.val] ∈ vrest[k.val]'(by omega) := by
                simpa [hm2] using horig.2
              simp only [hm1, List.getElem_cons_succ]; exact h2
            · have heq : k.val + 1 = brest.length := by omega
              have hm1 : (k.val + 1) % brest.length = 0 := by rw [heq, Nat.mod_self]
              have h2 := hbc ⟨brest.length + 1, by rw [hb]; simp⟩
              simp only [hb, hv, List.getElem_cons_succ, List.length_cons] at h2
              have h2' : edgeEnd ht_pos brest[k.val] ∈ v0 := by
                have hidx : (brest.length + 1 + 1) % (brest.length + 2) = 0 := by
                  have : brest.length + 1 + 1 = brest.length + 2 := by omega
                  rw [this, Nat.mod_self]
                have hbr : brest[k.val] = (b1 :: brest)[brest.length]'(by simp) := by
                  have hkv : k.val + 1 = brest.length := heq
                  rcases brest with _ | ⟨hd, tl⟩
                  · simp at hbrest_pos
                  · simp only [List.length_cons] at hkv ⊢
                    have : k.val = tl.length := by omega
                    simp only [this, List.getElem_cons_succ]
                rw [hbr]
                simpa [hidx] using h2.2
              simp only [hm1, List.getElem_cons_zero]
              exact Finset.mem_union_left _ h2'
          exact ⟨hstart, hend⟩
        m2_respects := m2_respects_glue ht_pos S hS b0 b1 false hu0 hu1 L' hdisj' hsub
          (by simpa using hlink_start) (by simpa using hlink_end)
        verts_orbit := by
          intro C' hC' c₁ h1 c₂ h2
          have hC'' : C' ∈ L' := hC'; dsimp [L'] at hC''
          simp only [List.mem_append, List.mem_cons] at hC''
          rcases hC'' with h1eq | hcl | h02eq | hvr
          · rw [h1eq] at h1 h2
            exact sameCornerOrbit_mono_glue ht_pos hu0 hu1
              (hS.verts_orbit v1 (by rw [hv]; simp) c₁ h1 c₂ h2)
          · exact sameCornerOrbit_mono_glue ht_pos hu0 hu1
              (hS.verts_orbit C' (by simp [hcl]) c₁ h1 c₂ h2)
          · rw [h02eq] at h1 h2
            have hA : ∀ x ∈ v0, ∀ y ∈ v0, SameCornerOrbit ht_pos
                (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 false)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hu1
                (hS.verts_orbit v0 (by rw [hv]; simp) x hx y hy)
            have hB : ∀ x ∈ v2, ∀ y ∈ v2, SameCornerOrbit ht_pos
                (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 false)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hu1
                (hS.verts_orbit v2 (by rw [hv]; simp) x hx y hy)
            have hstep : SameCornerOrbit ht_pos
                (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 false))
                (edgeStart ht_pos b0) (edgeEnd ht_pos b1) :=
              Relation.ReflTransGen.single
                (cornerStep_glue_start ht_pos S.mate S.flip b0 b1 false)
            exact orbit_union_of_link ht_pos hmate_s hflip_s hA hB hb0c.1 hb1c.2
              hstep c₁ h1 c₂ h2
          · exact sameCornerOrbit_mono_glue ht_pos hu0 hu1
              (hS.verts_orbit C' (by rw [hv]; simp [hvr]) c₁ h1 c₂ h2)
        used_connected := fun c₁ c₂ h1 h2 =>
          sameAllOrbit_mono_glue ht_pos hu0 hu1 (hS.used_connected c₁ c₂ h1 h2)
      }

/-- `CROSS_ADJ`: Glue `boundary[0]` and `boundary[1]` twisted (`L ≥ 3`), merging `v0 ∪ v1 ∪ v2`. -/
def crossAdjZero {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t) : OnlineState t :=
  match S.boundary, S.openVerts with
  | b0 :: b1 :: brest, v0 :: v1 :: v2 :: vrest =>
    { usedFaces   := S.usedFaces
      mate        := glueMate S.mate b0.1 b1.1
      flip        := glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)
      boundary    := brest
      openVerts   := (v0 ∪ v1 ∪ v2) :: vrest
      closedVerts := S.closedVerts }
  | _, _ => S

lemma crossAdjZero_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) (hL : 3 ≤ S.boundary.length) :
    (crossAdjZero S).Valid ht_pos := by
  rcases hb : S.boundary with _ | ⟨b0, _ | ⟨b1, brest⟩⟩
  · rw [hb] at hL; simp at hL
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vrest⟩⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have h0 : [] = brest := by have := hS.len_eq; rw [hb, hv] at this; simpa using this
      rw [hb, ← h0] at hL; simp at hL
    · have hlen : vrest.length + 1 = brest.length := by
        have := hS.len_eq; rw [hb, hv] at this; simp at this; omega
      have hbrest_pos : 0 < brest.length := by rw [hb] at hL; simp at hL; omega
      have hcross : crossAdjZero S =
          { usedFaces   := S.usedFaces
            mate        := glueMate S.mate b0.1 b1.1
            flip        := glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)
            boundary    := brest
            openVerts   := (v0 ∪ v1 ∪ v2) :: vrest
            closedVerts := S.closedVerts } := by simp [crossAdjZero, hb, hv]
      rw [hcross]
      have hnd := hS.boundary_nodup; rw [hb] at hnd
      have hb01 : b0.1 ≠ b1.1 := by
        intro heq; simp only [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (by simp [heq])
      have hu0 : S.mate b0.1 = none := hS.boundary_unmated b0.1 (by rw [hb]; simp)
      have hu1 : S.mate b1.1 = none := hS.boundary_unmated b1.1 (by rw [hb]; simp)
      have hbc := hS.boundary_corners
      have hb0c : edgeStart ht_pos b0 ∈ v0 ∧ edgeEnd ht_pos b0 ∈ v1 := by
        have h0 := hbc ⟨0, by rw [hb]; simp⟩
        simp only [hb, hv, List.getElem_cons_zero, List.length_cons] at h0
        simpa [Nat.mod_eq_of_lt (by omega : 1 < brest.length + 2)] using h0
      have hb1c : edgeStart ht_pos b1 ∈ v1 ∧ edgeEnd ht_pos b1 ∈ v2 := by
        have h1 := hbc ⟨1, by rw [hb]; simp⟩
        simp only [hb, hv, List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons] at h1
        simpa [Nat.mod_eq_of_lt (by omega : 2 < brest.length + 2)] using h1
      let L' := S.closedVerts ++ ((v0 ∪ v1 ∪ v2) :: vrest)
      have hperm0 : (S.closedVerts ++ S.openVerts).Perm (v0 :: v1 :: v2 :: (S.closedVerts ++ vrest)) := by
        rw [hv]
        refine List.perm_append_comm.trans ?_
        simp only [List.cons_append]
        exact List.Perm.cons v0 (List.Perm.cons v1 (List.Perm.cons v2 List.perm_append_comm))
      have hdisj' : L'.Pairwise Disjoint := by
        have hD := hS.verts_disjoint.perm hperm0 (fun h => h.symm)
        have hD' := pairwise_disjoint_merge_three hD
        have hp' : ((v0 ∪ v1 ∪ v2) :: (S.closedVerts ++ vrest)).Perm L' := by
          dsimp [L']
          exact List.perm_middle.symm
        exact hD'.perm hp' (fun h => h.symm)
      have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' := by
        intro C hC
        have hC' := hperm0.subset hC
        simp only [List.mem_cons] at hC'
        rcases hC' with h0 | h1 | h2 | hrest
        · rw [h0]; exact ⟨v0 ∪ v1 ∪ v2, by dsimp [L']; simp,
            Finset.subset_union_left.trans Finset.subset_union_left⟩
        · rw [h1]; exact ⟨v0 ∪ v1 ∪ v2, by dsimp [L']; simp,
            Finset.subset_union_right.trans Finset.subset_union_left⟩
        · rw [h2]; exact ⟨v0 ∪ v1 ∪ v2, by dsimp [L']; simp, Finset.subset_union_right⟩
        · simp only [List.mem_append] at hrest
          rcases hrest with hc | hr
          · exact ⟨C, by dsimp [L']; simp [hc], Finset.Subset.rfl⟩
          · exact ⟨C, by dsimp [L']; simp [hr], Finset.Subset.rfl⟩
      have hmate_s := glueMate_symm_of_unused hu0 hu1 hS.mate_symm
      have hflip_s := glueFlipFn_symm hu0 hu1 hS.mate_symm hS.flip_symm (f := glueFlip b0 b1 true)
      have huniq : ∀ x C', C' ∈ L' → x ∈ v0 ∪ v1 ∪ v2 → x ∈ C' → C' = v0 ∪ v1 ∪ v2 :=
        fun _ C' hC' hx hx' =>
          pairwise_disjoint_mem_eq hdisj' hC' (show v0 ∪ v1 ∪ v2 ∈ L' by dsimp [L']; simp) hx' hx
      have hlink_start : ∀ C' ∈ L', edgeStart ht_pos b0 ∈ C' ↔ edgeStart ht_pos b1 ∈ C' := by
        intro C' hC'
        constructor
        · intro h
          rw [huniq _ C' hC' (Finset.mem_union_left _ (Finset.mem_union_left _ hb0c.1)) h]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hb1c.1)
        · intro h
          rw [huniq _ C' hC' (Finset.mem_union_left _ (Finset.mem_union_right _ hb1c.1)) h]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hb0c.1)
      have hlink_end : ∀ C' ∈ L', edgeEnd ht_pos b0 ∈ C' ↔ edgeEnd ht_pos b1 ∈ C' := by
        intro C' hC'
        constructor
        · intro h
          rw [huniq _ C' hC' (Finset.mem_union_left _ (Finset.mem_union_right _ hb0c.2)) h]
          exact Finset.mem_union_right _ hb1c.2
        · intro h
          rw [huniq _ C' hC' (Finset.mem_union_right _ hb1c.2) h]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hb0c.2)
      refine {
        len_eq := by simp [hlen]
        mate_symm := hmate_s
        mate_irrefl := glueMate_irrefl hb01 hS.mate_irrefl
        flip_symm := hflip_s
        used_partition := used_partition_glue_internal S ht_pos hS b0 b1 brest (by rw [hb]; simp)
        boundary_nodup := by
          simp only [List.map_cons, List.nodup_cons] at hnd
          exact hnd.2.2
        boundary_unmated := boundary_unmated_glue_internal S ht_pos hS b0 b1 brest (by rw [hb]; simp)
        verts_nonempty := by
          intro C' hC'
          have hC'' : C' ∈ L' := hC'; dsimp [L'] at hC''
          simp only [List.mem_append, List.mem_cons] at hC''
          rcases hC'' with hc | h012 | hr
          · exact hS.verts_nonempty C' (by simp [hc])
          · rw [h012]; exact (hS.verts_nonempty v0 (by rw [hv]; simp)).mono
              (Finset.subset_union_left.trans Finset.subset_union_left)
          · exact hS.verts_nonempty C' (by rw [hv]; simp [hr])
        verts_disjoint := hdisj'
        verts_cover := fun c => by
          rw [hS.verts_cover c]
          constructor
          · rintro ⟨C, hC, hc⟩
            rcases hsub C hC with ⟨C', hC', hCC'⟩
            exact ⟨C', hC', hCC' hc⟩
          · rintro ⟨C', hC', hc⟩
            have hC'' : C' ∈ L' := hC'; dsimp [L'] at hC''
            simp only [List.mem_append, List.mem_cons] at hC''
            rcases hC'' with hc' | h012 | hr
            · exact ⟨C', by simp [hc'], hc⟩
            · rw [h012] at hc
              simp only [Finset.mem_union] at hc
              rcases hc with (h0 | h1) | h2
              · exact ⟨v0, by rw [hv]; simp, h0⟩
              · exact ⟨v1, by rw [hv]; simp, h1⟩
              · exact ⟨v2, by rw [hv]; simp, h2⟩
            · exact ⟨C', by rw [hv]; simp [hr], hc⟩
        boundary_corners := by
          intro k
          have hkt : k.val < brest.length := k.isLt
          have horig := hbc ⟨k.val + 2, by rw [hb]; simp⟩
          simp only [hb, hv, List.getElem_cons_succ, List.length_cons] at horig
          have hstart : edgeStart ht_pos brest[k.val] ∈
              ((v0 ∪ v1 ∪ v2) :: vrest)[k.val]'(by simp; omega) := by
            rcases k with ⟨kv, hkv⟩
            cases kv with
            | zero =>
              have h1 : edgeStart ht_pos brest[0] ∈ v2 := by simpa using horig.1
              simp [Finset.mem_union_right _ h1]
            | succ k' =>
              have h1 : edgeStart ht_pos brest[k' + 1] ∈ vrest[k']'(by dsimp at hkv; omega) := by
                simpa using horig.1
              exact h1
          have hend : edgeEnd ht_pos brest[k.val] ∈
              ((v0 ∪ v1 ∪ v2) :: vrest)[(k.val + 1) % brest.length]'(by
                have := Nat.mod_lt (k.val + 1) hbrest_pos; simp; omega) := by
            by_cases hlast : k.val + 1 < brest.length
            · have hm1 : (k.val + 1) % brest.length = k.val + 1 := Nat.mod_eq_of_lt hlast
              have hm2 : (k.val + 2 + 1) % (brest.length + 2) = k.val + 3 := Nat.mod_eq_of_lt (by omega)
              have h2 : edgeEnd ht_pos brest[k.val] ∈ vrest[k.val]'(by omega) := by
                simpa [hm2] using horig.2
              simp only [hm1, List.getElem_cons_succ]; exact h2
            · have heq : k.val + 1 = brest.length := by omega
              have hm1 : (k.val + 1) % brest.length = 0 := by rw [heq, Nat.mod_self]
              have h2 := hbc ⟨brest.length + 1, by rw [hb]; simp⟩
              simp only [hb, hv, List.getElem_cons_succ, List.length_cons] at h2
              have h2' : edgeEnd ht_pos brest[k.val] ∈ v0 := by
                have hidx : (brest.length + 1 + 1) % (brest.length + 2) = 0 := by
                  have : brest.length + 1 + 1 = brest.length + 2 := by omega
                  rw [this, Nat.mod_self]
                have hbr : brest[k.val] = (b1 :: brest)[brest.length]'(by simp) := by
                  have hkv : k.val + 1 = brest.length := heq
                  rcases brest with _ | ⟨hd, tl⟩
                  · simp at hbrest_pos
                  · simp only [List.length_cons] at hkv ⊢
                    have : k.val = tl.length := by omega
                    simp only [this, List.getElem_cons_succ]
                rw [hbr]
                simpa [hidx] using h2.2
              simp only [hm1, List.getElem_cons_zero]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ h2')
          exact ⟨hstart, hend⟩
        m2_respects := m2_respects_glue ht_pos S hS b0 b1 true hu0 hu1 L' hdisj' hsub
          (by simpa using hlink_start) (by simpa using hlink_end)
        verts_orbit := by
          intro C' hC' c₁ h1 c₂ h2
          have hC'' : C' ∈ L' := hC'; dsimp [L'] at hC''
          simp only [List.mem_append, List.mem_cons] at hC''
          rcases hC'' with hc | h012 | hr
          · exact sameCornerOrbit_mono_glue ht_pos hu0 hu1
              (hS.verts_orbit C' (by simp [hc]) c₁ h1 c₂ h2)
          · rw [h012] at h1 h2
            have hA0 : ∀ x ∈ v0, ∀ y ∈ v0, SameCornerOrbit ht_pos
                (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hu1
                (hS.verts_orbit v0 (by rw [hv]; simp) x hx y hy)
            have hA1 : ∀ x ∈ v1, ∀ y ∈ v1, SameCornerOrbit ht_pos
                (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hu1
                (hS.verts_orbit v1 (by rw [hv]; simp) x hx y hy)
            have hA2 : ∀ x ∈ v2, ∀ y ∈ v2, SameCornerOrbit ht_pos
                (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hu1
                (hS.verts_orbit v2 (by rw [hv]; simp) x hx y hy)
            have hstep01 : SameCornerOrbit ht_pos (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true))
                (edgeStart ht_pos b0) (edgeStart ht_pos b1) :=
              Relation.ReflTransGen.single
                (cornerStep_glue_start ht_pos S.mate S.flip b0 b1 true)
            have hstep12 : SameCornerOrbit ht_pos (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true))
                (edgeEnd ht_pos b0) (edgeEnd ht_pos b1) :=
              Relation.ReflTransGen.single
                (cornerStep_glue_end ht_pos S.mate S.flip b0 b1 true)
            have h01 := orbit_union_of_link ht_pos hmate_s hflip_s hA0 hA1 hb0c.1 hb1c.1 hstep01
            exact orbit_union_of_link ht_pos hmate_s hflip_s h01 hA2
              (Finset.mem_union_right _ hb0c.2) hb1c.2 hstep12 c₁ h1 c₂ h2
          · exact sameCornerOrbit_mono_glue ht_pos hu0 hu1
              (hS.verts_orbit C' (by rw [hv]; simp [hr]) c₁ h1 c₂ h2)
        used_connected := fun c₁ c₂ h1 h2 =>
          sameAllOrbit_mono_glue ht_pos hu0 hu1 (hS.used_connected c₁ c₂ h1 h2)
      }

/-- `CLOSE_T`: Close a 2-edge boundary twisted (`L = 2`), merging the last 2 vertices into 1. -/
def closeTwisted {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t) : OnlineState t :=
  match S.boundary, S.openVerts with
  | [b0, b1], [v0, v1] =>
    { usedFaces   := S.usedFaces
      mate        := glueMate S.mate b0.1 b1.1
      flip        := glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)
      boundary    := []
      openVerts   := []
      closedVerts := (v0 ∪ v1) :: S.closedVerts }
  | _, _ => S

lemma closeTwisted_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) (hL : S.boundary.length = 2) :
    (closeTwisted S).Valid ht_pos := by
  rcases hb : S.boundary with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
  · rw [hb] at hL; simp at hL
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have hct : closeTwisted S =
          { usedFaces   := S.usedFaces
            mate        := glueMate S.mate b0.1 b1.1
            flip        := glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)
            boundary    := []
            openVerts   := []
            closedVerts := (v0 ∪ v1) :: S.closedVerts } := by simp [closeTwisted, hb, hv]
      rw [hct]
      have hnd := hS.boundary_nodup; rw [hb] at hnd
      have hb01 : b0.1 ≠ b1.1 := by
        intro heq; simp only [List.map_cons, List.nodup_cons] at hnd; exact hnd.1 (by simp [heq])
      have hu0 : S.mate b0.1 = none := hS.boundary_unmated b0.1 (by rw [hb]; simp)
      have hu1 : S.mate b1.1 = none := hS.boundary_unmated b1.1 (by rw [hb]; simp)
      have hbc := hS.boundary_corners
      have hb0c : edgeStart ht_pos b0 ∈ v0 ∧ edgeEnd ht_pos b0 ∈ v1 := by
        simpa [hb, hv] using hbc ⟨0, by rw [hb]; simp⟩
      have hb1c : edgeStart ht_pos b1 ∈ v1 ∧ edgeEnd ht_pos b1 ∈ v0 := by
        simpa [hb, hv] using hbc ⟨1, by rw [hb]; simp⟩
      let L' := (v0 ∪ v1) :: S.closedVerts
      have hperm0 : (S.closedVerts ++ S.openVerts).Perm (v0 :: v1 :: S.closedVerts) := by
        rw [hv]; exact List.perm_append_comm
      have hdisj' : L'.Pairwise Disjoint :=
        pairwise_disjoint_merge_head (hS.verts_disjoint.perm hperm0 (fun h => h.symm))
      have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' := by
        intro C hC
        have hC' := hperm0.subset hC
        simp only [List.mem_cons] at hC'
        rcases hC' with h0 | h1 | hc
        · rw [h0]; exact ⟨v0 ∪ v1, by simp [L'], Finset.subset_union_left⟩
        · rw [h1]; exact ⟨v0 ∪ v1, by simp [L'], Finset.subset_union_right⟩
        · exact ⟨C, by simp [L', hc], Finset.Subset.rfl⟩
      have hmate_s := glueMate_symm_of_unused hu0 hu1 hS.mate_symm
      have hflip_s := glueFlipFn_symm hu0 hu1 hS.mate_symm hS.flip_symm (f := glueFlip b0 b1 true)
      have huniq : ∀ x C', C' ∈ L' → x ∈ v0 ∪ v1 → x ∈ C' → C' = v0 ∪ v1 :=
        fun _ C' hC' hx hx' =>
          pairwise_disjoint_mem_eq hdisj' hC' (show v0 ∪ v1 ∈ L' by simp [L']) hx' hx
      refine {
        len_eq := by simp [closeTwisted, hb, hv]
        mate_symm := by simpa [closeTwisted, hb, hv] using hmate_s
        mate_irrefl := by simpa [closeTwisted, hb, hv] using glueMate_irrefl hb01 hS.mate_irrefl
        flip_symm := by simpa [closeTwisted, hb, hv] using hflip_s
        used_partition := by
          simpa [closeTwisted, hb, hv] using
            used_partition_glue_internal S ht_pos hS b0 b1 [] (by rw [hb]; simp)
        boundary_nodup := by simp [closeTwisted, hb, hv]
        boundary_unmated := by simp [closeTwisted, hb, hv]
        verts_nonempty := by
          intro C' hC'; simp only [closeTwisted, hb, hv, List.append_nil, List.mem_cons] at hC'
          rcases hC' with rfl | hc
          · exact (hS.verts_nonempty v0 (by rw [hv]; simp)).mono Finset.subset_union_left
          · exact hS.verts_nonempty C' (by simp [hc])
        verts_disjoint := by simpa only [List.append_nil] using hdisj'
        verts_cover := fun c => by
          simp only [List.append_nil]
          rw [hS.verts_cover c]
          constructor
          · rintro ⟨C, hC, hc⟩
            rcases hsub C hC with ⟨C', hC', hCC'⟩
            exact ⟨C', hC', hCC' hc⟩
          · rintro ⟨C', hC', hc⟩
            simp only [L', List.mem_cons] at hC'
            rcases hC' with h01 | hc'
            · rw [h01] at hc
              rcases Finset.mem_union.mp hc with h0 | h1
              · exact ⟨v0, by rw [hv]; simp, h0⟩
              · exact ⟨v1, by rw [hv]; simp, h1⟩
            · exact ⟨C', by simp [hc'], hc⟩
        boundary_corners := fun k => Fin.elim0 k
        m2_respects := by
          simpa only [List.append_nil] using
            m2_respects_glue ht_pos S hS b0 b1 true hu0 hu1 L' hdisj' hsub
              (fun C' hC' => ⟨fun h => by
                  rw [huniq _ C' hC' (Finset.mem_union_left _ hb0c.1) h]
                  exact Finset.mem_union_right _ hb1c.1,
                fun h => by
                  rw [huniq _ C' hC' (Finset.mem_union_right _ hb1c.1) h]
                  exact Finset.mem_union_left _ hb0c.1⟩)
              (fun C' hC' => ⟨fun h => by
                  rw [huniq _ C' hC' (Finset.mem_union_right _ hb0c.2) h]
                  exact Finset.mem_union_left _ hb1c.2,
                fun h => by
                  rw [huniq _ C' hC' (Finset.mem_union_left _ hb1c.2) h]
                  exact Finset.mem_union_right _ hb0c.2⟩)
        verts_orbit := by
          intro C' hC' c₁ h1 c₂ h2
          simp only [closeTwisted, hb, hv, List.append_nil, List.mem_cons] at hC' ⊢
          rcases hC' with rfl | hc
          · have hA : ∀ x ∈ v0, ∀ y ∈ v0, SameCornerOrbit ht_pos
                (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hu1
                (hS.verts_orbit v0 (by rw [hv]; simp) x hx y hy)
            have hB : ∀ x ∈ v1, ∀ y ∈ v1, SameCornerOrbit ht_pos
                (glueMate S.mate b0.1 b1.1)
                (glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 true)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hu1
                (hS.verts_orbit v1 (by rw [hv]; simp) x hx y hy)
            have hstep := Relation.ReflTransGen.single
              (cornerStep_glue_start ht_pos S.mate S.flip b0 b1 true)
            exact orbit_union_of_link ht_pos hmate_s hflip_s hA hB hb0c.1 hb1c.1
              hstep c₁ h1 c₂ h2
          · exact sameCornerOrbit_mono_glue ht_pos hu0 hu1
              (hS.verts_orbit C' (by simp [hc]) c₁ h1 c₂ h2)
        used_connected := fun c₁ c₂ h1 h2 => by
          simp only [closeTwisted, hb, hv] at h1 h2 ⊢
          exact sameAllOrbit_mono_glue ht_pos hu0 hu1
            (hS.used_connected c₁ c₂ h1 h2)
      }
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
  · rw [hb] at hL; simp at hL

/-- `CLOSE_U`: Close a 2-edge boundary untwisted (`L = 2`), sealing the last 2 vertices separately. -/
def closeUntwisted {m : ℕ} {t : Fin m → ℕ} (S : OnlineState t) : OnlineState t :=
  match S.boundary, S.openVerts with
  | [b0, b1], [v0, v1] =>
    { usedFaces   := S.usedFaces
      mate        := glueMate S.mate b0.1 b1.1
      flip        := glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 false)
      boundary    := []
      openVerts   := []
      closedVerts := v0 :: v1 :: S.closedVerts }
  | _, _ => S

lemma closeUntwisted_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) (hL : S.boundary.length = 2) :
    (closeUntwisted S).Valid ht_pos := by
  rcases hb : S.boundary with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
  · rw [hb] at hL; simp at hL
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have hcu : closeUntwisted S =
          { usedFaces   := S.usedFaces
            mate        := glueMate S.mate b0.1 b1.1
            flip        := glueFlipFn S.flip b0.1 b1.1 (glueFlip b0 b1 false)
            boundary    := []
            openVerts   := []
            closedVerts := v0 :: v1 :: S.closedVerts } := by simp [closeUntwisted, hb, hv]
      rw [hcu]
      have hnd := hS.boundary_nodup; rw [hb] at hnd
      have hb01 : b0.1 ≠ b1.1 := by
        intro heq; simp only [List.map_cons, List.nodup_cons] at hnd; exact hnd.1 (by simp [heq])
      have hu0 : S.mate b0.1 = none := hS.boundary_unmated b0.1 (by rw [hb]; simp)
      have hu1 : S.mate b1.1 = none := hS.boundary_unmated b1.1 (by rw [hb]; simp)
      have hbc := hS.boundary_corners
      have hb0c : edgeStart ht_pos b0 ∈ v0 ∧ edgeEnd ht_pos b0 ∈ v1 := by
        simpa [hb, hv] using hbc ⟨0, by rw [hb]; simp⟩
      have hb1c : edgeStart ht_pos b1 ∈ v1 ∧ edgeEnd ht_pos b1 ∈ v0 := by
        simpa [hb, hv] using hbc ⟨1, by rw [hb]; simp⟩
      let L' := v0 :: v1 :: S.closedVerts
      have hperm0 : (S.closedVerts ++ S.openVerts).Perm L' := by
        rw [hv]; exact List.perm_append_comm
      have hdisj' : L'.Pairwise Disjoint := hS.verts_disjoint.perm hperm0 (fun h => h.symm)
      have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' :=
        fun C hC => ⟨C, hperm0.subset hC, Finset.Subset.rfl⟩
      have hmate_s := glueMate_symm_of_unused hu0 hu1 hS.mate_symm
      have hflip_s := glueFlipFn_symm hu0 hu1 hS.mate_symm hS.flip_symm (f := glueFlip b0 b1 false)
      have huniq0 : ∀ x C', C' ∈ L' → x ∈ v0 → x ∈ C' → C' = v0 :=
        fun _ C' hC' hx hx' =>
          pairwise_disjoint_mem_eq hdisj' hC' (show v0 ∈ L' by simp [L']) hx' hx
      have huniq1 : ∀ x C', C' ∈ L' → x ∈ v1 → x ∈ C' → C' = v1 :=
        fun _ C' hC' hx hx' =>
          pairwise_disjoint_mem_eq hdisj' hC' (show v1 ∈ L' by simp [L']) hx' hx
      refine {
        len_eq := by simp [closeUntwisted, hb, hv]
        mate_symm := by simpa [closeUntwisted, hb, hv] using hmate_s
        mate_irrefl := by simpa [closeUntwisted, hb, hv] using glueMate_irrefl hb01 hS.mate_irrefl
        flip_symm := by simpa [closeUntwisted, hb, hv] using hflip_s
        used_partition := by
          simpa [closeUntwisted, hb, hv] using
            used_partition_glue_internal S ht_pos hS b0 b1 [] (by rw [hb]; simp)
        boundary_nodup := by simp [closeUntwisted, hb, hv]
        boundary_unmated := by simp [closeUntwisted, hb, hv]
        verts_nonempty := fun C' hC' => by
          simp only [closeUntwisted, hb, hv, List.append_nil] at hC'
          exact hS.verts_nonempty C' (hperm0.symm.subset hC')
        verts_disjoint := by simpa only [List.append_nil] using hdisj'
        verts_cover := fun c => by
          simp only [List.append_nil]
          rw [hS.verts_cover c]
          exact ⟨fun ⟨C, hC, hc⟩ => ⟨C, hperm0.subset hC, hc⟩,
                 fun ⟨C, hC, hc⟩ => ⟨C, hperm0.symm.subset hC, hc⟩⟩
        boundary_corners := fun k => Fin.elim0 k
        m2_respects := by
          simpa only [List.append_nil] using
            m2_respects_glue ht_pos S hS b0 b1 false hu0 hu1 L' hdisj' hsub
              (fun C' hC' => ⟨fun h => by rw [huniq0 _ C' hC' hb0c.1 h]; exact hb1c.2,
                fun h => by rw [huniq0 _ C' hC' hb1c.2 h]; exact hb0c.1⟩)
              (fun C' hC' => ⟨fun h => by rw [huniq1 _ C' hC' hb0c.2 h]; exact hb1c.1,
                fun h => by rw [huniq1 _ C' hC' hb1c.1 h]; exact hb0c.2⟩)
        verts_orbit := fun C' hC' c₁ h1 c₂ h2 => by
          simp only [closeUntwisted, hb, hv, List.append_nil] at hC' ⊢
          exact sameCornerOrbit_mono_glue ht_pos hu0 hu1
            (hS.verts_orbit C' (hperm0.symm.subset hC') c₁ h1 c₂ h2)
        used_connected := fun c₁ c₂ h1 h2 => by
          simp only [closeUntwisted, hb, hv] at h1 h2 ⊢
          exact sameAllOrbit_mono_glue ht_pos hu0 hu1
            (hS.used_connected c₁ c₂ h1 h2)
      }
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
  · rw [hb] at hL; simp at hL

/-! ### 6b. `ATTACH` (`t j ≥ 2`), `ATTACH_MONOGON` (`t j = 1`), `CROSS_NONADJ`, and conservation laws -/

lemma attachFace_open_edges {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (j : Fin m) (hj : 2 ≤ t j) :
    let newEdges : List (Side t × Bool) :=
      List.ofFn (fun r : Fin (t j - 1) => (⟨j, ⟨r.val + 1, by omega⟩⟩, true))
    let newVerts : List (Finset (Side t)) :=
      List.ofFn (fun r : Fin (t j - 2) => ({⟨j, ⟨r.val + 1, by omega⟩⟩} : Finset (Side t)))
    newEdges.length = t j - 1 ∧ newVerts.length = t j - 2 := by
  simp

/-- `ATTACH j` at `boundary[0]` for any unused face `j` with `2 ≤ t j` and any `1 ≤ L`. -/
def attachFace {m : ℕ} {t : Fin m → ℕ} (j : Fin m) (hj : 2 ≤ t j) (S : OnlineState t) :
    OnlineState t :=
  let s0 : Side t := ⟨j, ⟨0, by omega⟩⟩
  let slast : Side t := ⟨j, ⟨t j - 1, by omega⟩⟩
  let newEdges : List (Side t × Bool) :=
    List.ofFn (fun r : Fin (t j - 1) => (⟨j, ⟨r.val + 1, by omega⟩⟩, true))
  let newVerts : List (Finset (Side t)) :=
    List.ofFn (fun r : Fin (t j - 2) => ({⟨j, ⟨r.val + 1, by omega⟩⟩} : Finset (Side t)))
  match S.boundary, S.openVerts with
  | [b0], [v0] =>
    { usedFaces   := insert j S.usedFaces
      mate        := glueMate S.mate b0.1 s0
      flip        := glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)
      boundary    := newEdges
      openVerts   := (v0 ∪ {s0, slast}) :: newVerts
      closedVerts := S.closedVerts }
  | b0 :: brest, v0 :: v1 :: vrest =>
    { usedFaces   := insert j S.usedFaces
      mate        := glueMate S.mate b0.1 s0
      flip        := glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)
      boundary    := newEdges ++ brest
      openVerts   := (v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: vrest)
      closedVerts := S.closedVerts }
  | _, _ => S

lemma finPrev_zero {k : ℕ} (hk : 0 < k) :
    finPrev hk ⟨0, hk⟩ = ⟨k - 1, by omega⟩ := by
  apply Fin.ext; dsimp [finPrev]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]

lemma finPrev_succ {k : ℕ} (hk : 0 < k) (r : ℕ) (hr : r + 1 < k) :
    finPrev hk ⟨r + 1, hr⟩ = ⟨r, by omega⟩ := by
  apply Fin.ext; dsimp [finPrev]
  have : r + 1 + k - 1 = r + k := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma attachFace_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (j : Fin m) (hj : 2 ≤ t j)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hunused : j ∉ S.usedFaces) (hL : 1 ≤ S.boundary.length) :
    (attachFace j hj S).Valid ht_pos := by
  let s0 : Side t := ⟨j, ⟨0, by omega⟩⟩
  let slast : Side t := ⟨j, ⟨t j - 1, by omega⟩⟩
  let newEdges : List (Side t × Bool) :=
    List.ofFn (fun r : Fin (t j - 1) => (⟨j, ⟨r.val + 1, by omega⟩⟩, true))
  let newVerts : List (Finset (Side t)) :=
    List.ofFn (fun r : Fin (t j - 2) => ({⟨j, ⟨r.val + 1, by omega⟩⟩} : Finset (Side t)))
  have hs0_start : edgeStart ht_pos (s0, true) = slast := by
    change (⟨j, finPrev (ht_pos j) ⟨0, by omega⟩⟩ : Side t) = slast
    simp [slast, finPrev_zero]
  have hs0_end : edgeEnd ht_pos (s0, true) = s0 := rfl
  have hs0_not_used : s0.1 ∉ S.usedFaces := hunused
  have hs0_unmated : S.mate s0 = none := by
    cases h : S.mate s0 with
    | none => rfl
    | some s' => exact absurd ((hS.used_partition s0).mpr (Or.inl (by simp [h]))) hs0_not_used
  have hj_not_in_C : ∀ C ∈ S.closedVerts ++ S.openVerts, ∀ r : Fin (t j), (⟨j, r⟩ : Side t) ∉ C := by
    intro C hC r hr
    exact hunused ((hS.verts_cover ⟨j, r⟩).mpr ⟨C, hC, hr⟩)
  have hnew_disj_old : ∀ C ∈ S.closedVerts ++ S.openVerts, ∀ X ∈ newVerts, Disjoint C X := by
    intro C hC X hX
    simp only [newVerts, List.mem_ofFn] at hX
    rcases hX with ⟨r, rfl⟩
    exact Finset.disjoint_singleton_right.mpr (hj_not_in_C C hC ⟨r.val + 1, by omega⟩)
  have hnew_pairwise : newVerts.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i k hi hk hik
    simp only [newVerts, List.length_ofFn] at hi hk
    simp only [newVerts, List.getElem_ofFn, Finset.disjoint_singleton]
    intro heq
    have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
    dsimp at hval; omega
  have hnew_s0_disj : ∀ X ∈ newVerts, s0 ∉ X := by
    intro X hX; simp only [newVerts, List.mem_ofFn] at hX
    rcases hX with ⟨r, rfl⟩
    simp only [Finset.mem_singleton]
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2); dsimp [s0] at this; omega
  have hnew_slast_disj : ∀ X ∈ newVerts, slast ∉ X := by
    intro X hX; simp only [newVerts, List.mem_ofFn] at hX
    rcases hX with ⟨r, rfl⟩
    simp only [Finset.mem_singleton]
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2); dsimp [slast] at this; omega
  have hs0_ne_slast : s0 ≠ slast := by
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2); dsimp [s0, slast] at this; omega
  have hnewEdges_nodup : (newEdges.map Prod.fst).Nodup := by
    simp only [newEdges, List.map_ofFn]
    apply List.nodup_ofFn.mpr
    intro r1 r2 h
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    dsimp at this; exact Fin.ext (by omega)
  have hnewEdges_not_s0 : s0 ∉ newEdges.map Prod.fst := by
    simp only [newEdges, List.map_ofFn, List.mem_ofFn]
    rintro ⟨r, h⟩; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2); dsimp [s0] at this; omega
  have hnewEdges_not_old : ∀ s ∈ newEdges.map Prod.fst, s.1 ∉ S.usedFaces := by
    simp only [newEdges, List.map_ofFn, List.mem_ofFn]
    rintro _ ⟨r, rfl⟩; exact hunused
  have hnewEdges_unmated : ∀ s ∈ newEdges.map Prod.fst, S.mate s = none := by
    intro s hs
    cases hm : S.mate s with
    | none => rfl
    | some s' => exact absurd ((hS.used_partition s).mpr (Or.inl (by simp [hm]))) (hnewEdges_not_old s hs)
  have hnewEdge_start : ∀ r : Fin (t j - 1),
      edgeStart ht_pos (⟨j, ⟨r.val + 1, by omega⟩⟩, true) = ⟨j, ⟨r.val, by omega⟩⟩ := by
    intro r; simp [edgeStart_true, finPrev_succ]
  have hnewEdge_end : ∀ r : Fin (t j - 1),
      edgeEnd ht_pos (⟨j, ⟨r.val + 1, by omega⟩⟩, true) = ⟨j, ⟨r.val + 1, by omega⟩⟩ := by
    intro r; rfl
  have hface_partition : ∀ s : Side t,
      s.1 = j → s = s0 ∨ s ∈ newEdges.map Prod.fst := by
    rintro ⟨j', r⟩ h; dsimp at h; subst h
    by_cases hr0 : r.val = 0
    · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext hr0))
    · right; simp only [newEdges, List.map_ofFn, List.mem_ofFn]
      refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
  have hface_cover : ∀ c : Side t,
      c.1 = j → c = s0 ∨ c = slast ∨ ∃ X ∈ newVerts, c ∈ X := by
    rintro ⟨j', r⟩ h; dsimp at h; subst h
    by_cases hr0 : r.val = 0
    · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext hr0))
    · by_cases hrl : r.val = t j' - 1
      · right; left; exact Sigma.ext rfl (heq_of_eq (Fin.ext hrl))
      · right; right
        refine ⟨{⟨j', ⟨r.val, by omega⟩⟩}, ?_, Finset.mem_singleton_self _⟩
        simp only [newVerts, List.mem_ofFn]
        exact ⟨⟨r.val - 1, by omega⟩, congrArg (fun x => ({⟨j', x⟩} : Finset (Side t))) (Fin.ext (by dsimp; omega))⟩
  -- Split on L = 1 vs L ≥ 2
  rcases hb : S.boundary with _ | ⟨b0, brest⟩
  · rw [hb] at hL; simp at hL
  · have hb0_mem : b0.1 ∈ S.boundary.map Prod.fst := by rw [hb]; simp
    have hb0_used : b0.1.1 ∈ S.usedFaces := (hS.used_partition b0.1).mpr (Or.inr hb0_mem)
    have hb0_ne_s0 : b0.1 ≠ s0 := by intro h; rw [h] at hb0_used; exact hunused hb0_used
    have hu0 : S.mate b0.1 = none := hS.boundary_unmated b0.1 hb0_mem
    have hmate_s := glueMate_symm_of_unused hu0 hs0_unmated hS.mate_symm
    have hflip_s := glueFlipFn_symm hu0 hs0_unmated hS.mate_symm hS.flip_symm
      (f := glueFlip b0 (s0, true) false)
    have hconn : ∀ c₁ c₂ : Side t, c₁.1 ∈ insert j S.usedFaces → c₂.1 ∈ insert j S.usedFaces →
        SameAllOrbit ht_pos (glueMate S.mate b0.1 s0)
          (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) c₁ c₂ := by
      have hlink := sameCornerOrbit_to_all ht_pos
        (Relation.ReflTransGen.single (cornerStep_glue_end ht_pos S.mate S.flip b0 (s0, true) false))
      simp only [Bool.false_eq_true, ↓reduceIte, hs0_start] at hlink
      have hlink_rev := sameAllOrbit_symm ht_pos hmate_s hflip_s hlink
      have hend_used : (edgeEnd ht_pos b0).1 ∈ S.usedFaces := by
        have : (edgeEnd ht_pos b0).1 = b0.1.1 := by rcases b0 with ⟨_, o⟩; cases o <;> simp [edgeEnd, endFlag, corner]
        rw [this]; exact hb0_used
      intro c₁ c₂ h1 h2
      simp only [Finset.mem_insert] at h1 h2
      rcases h1 with h1j | h1o <;> rcases h2 with h2j | h2o
      · rcases c₁ with ⟨j1, r1⟩; rcases c₂ with ⟨j2, r2⟩; dsimp at h1j h2j; subst h1j; subst h2j
        exact sameAllOrbit_same_face ht_pos _ _ j2 r1 r2
      · rcases c₁ with ⟨j1, r1⟩; dsimp at h1j; subst h1j
        exact Relation.ReflTransGen.trans
          (sameAllOrbit_same_face ht_pos _ _ j1 r1 ⟨t j1 - 1, by omega⟩)
          (Relation.ReflTransGen.trans hlink_rev
            (sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected _ _ hend_used h2o)))
      · rcases c₂ with ⟨j2, r2⟩; dsimp at h2j; subst h2j
        exact Relation.ReflTransGen.trans
          (sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected _ _ h1o hend_used))
          (Relation.ReflTransGen.trans hlink
            (sameAllOrbit_same_face ht_pos _ _ j2 ⟨t j2 - 1, by omega⟩ r2))
      · exact sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected _ _ h1o h2o)
    cases hbrest : brest with
    | nil =>
      -- Case L = 1
      rcases hv : S.openVerts with _ | ⟨v0, vs⟩
      · have := hS.len_eq; rw [hb, hbrest, hv] at this; simp at this
      · have hvsnil : vs = [] := List.eq_nil_of_length_eq_zero (by
          have := hS.len_eq; rw [hb, hbrest, hv] at this; simpa using this)
        subst hvsnil
        have hbc0 := hS.boundary_corners ⟨0, by rw [hb, hbrest]; simp⟩
        simp only [hb, hbrest, hv, List.getElem_cons_zero, List.length_cons, List.length_nil,
          Nat.mod_one] at hbc0
        let L' := S.closedVerts ++ ((v0 ∪ {s0, slast}) :: newVerts)
        have hperm0 : (S.closedVerts ++ S.openVerts).Perm (v0 :: S.closedVerts) := by
          rw [hv]; exact List.perm_append_comm
        have hdisj_old : (v0 :: S.closedVerts).Pairwise Disjoint :=
          hS.verts_disjoint.perm hperm0 (fun h => h.symm)
        have hdisj_L' : L'.Pairwise Disjoint := by
          have hp : ((v0 ∪ {s0, slast}) :: (S.closedVerts ++ newVerts)).Perm L' :=
            List.perm_middle.symm
          have hD : ((v0 ∪ {s0, slast}) :: (S.closedVerts ++ newVerts)).Pairwise Disjoint := by
            rw [List.pairwise_cons]
            refine ⟨?_, ?_⟩
            · intro X hX
              simp only [List.mem_append] at hX
              rcases hX with hc | hn
              · have hv0c : Disjoint v0 X := (List.pairwise_cons.mp hdisj_old).1 X hc
                have hs0c : s0 ∉ X := hj_not_in_C X (by simp [hc]) ⟨0, by omega⟩
                have hlc : slast ∉ X := hj_not_in_C X (by simp [hc]) ⟨t j - 1, by omega⟩
                exact Finset.disjoint_union_left.mpr ⟨hv0c, by simp [Finset.disjoint_left, hs0c, hlc]⟩
              · have hv0n : Disjoint v0 X := hnew_disj_old v0 (by rw [hv]; simp) X hn
                exact Finset.disjoint_union_left.mpr ⟨hv0n, by
                  simp [Finset.disjoint_left, hnew_s0_disj X hn, hnew_slast_disj X hn]⟩
            · rw [List.pairwise_append]
              exact ⟨(List.pairwise_cons.mp hdisj_old).2, hnew_pairwise,
                fun C hC X hX => hnew_disj_old C (by simp [hC]) X hX⟩
          exact hD.perm hp (fun h => h.symm)
        have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' := by
          intro C hC
          have hC' := hperm0.subset hC
          simp only [List.mem_cons] at hC'
          rcases hC' with h0 | hc
          · rw [h0]; exact ⟨v0 ∪ {s0, slast}, by dsimp [L']; simp, Finset.subset_union_left⟩
          · exact ⟨C, by dsimp [L']; simp [hc], Finset.Subset.rfl⟩
        have huniq : ∀ x C', C' ∈ L' → x ∈ v0 ∪ {s0, slast} → x ∈ C' → C' = v0 ∪ {s0, slast} :=
          fun _ C' hC' hx hx' =>
            pairwise_disjoint_mem_eq hdisj_L' hC' (show v0 ∪ {s0, slast} ∈ L' by dsimp [L']; simp) hx' hx
        refine {
          len_eq := by simp [attachFace, hb, hbrest, hv, newEdges, newVerts]; omega
          mate_symm := by simpa [attachFace, hb, hbrest, hv] using hmate_s
          mate_irrefl := by simpa [attachFace, hb, hbrest, hv] using glueMate_irrefl hb0_ne_s0 hS.mate_irrefl
          flip_symm := by simpa [attachFace, hb, hbrest, hv] using hflip_s
          used_partition := fun s => by
            have h_uf : (attachFace j hj S).usedFaces = insert j S.usedFaces := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_m : (attachFace j hj S).mate = glueMate S.mate b0.1 s0 := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_b : (attachFace j hj S).boundary = newEdges := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [h_uf, h_m, h_b, Finset.mem_insert]
            by_cases hs0' : s = s0
            · subst hs0'; simp [glueMate, hb0_ne_s0.symm, s0]
            · by_cases hb0' : s = b0.1
              · subst hb0'; simp [glueMate, hb0_used]
              · simp only [glueMate, hb0', hs0', ↓reduceIte]
                by_cases hsj : s.1 = j
                · rcases hface_partition s hsj with rfl | hmem
                  · exact absurd rfl hs0'
                  · simp [hsj, hmem]
                · rw [hS.used_partition s, hb, hbrest]
                  have hnot : s ∉ newEdges.map Prod.fst := by
                    simp only [newEdges, List.map_ofFn, List.mem_ofFn]
                    rintro ⟨r, hr⟩; exact hsj (by rw [← hr]; rfl)
                  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
                    hb0', hsj, hnot, false_or, or_false]
          boundary_nodup := by
            have h_b : (attachFace j hj S).boundary = newEdges := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [h_b]; exact hnewEdges_nodup
          boundary_unmated := fun s hs => by
            have h_b : (attachFace j hj S).boundary = newEdges := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_m : (attachFace j hj S).mate = glueMate S.mate b0.1 s0 := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [h_b] at hs; rw [h_m]
            have h1 : s ≠ b0.1 := fun h => hnewEdges_not_old s hs (h ▸ hb0_used)
            have h2 : s ≠ s0 := fun h => hnewEdges_not_s0 (h ▸ hs)
            simp [glueMate, h1, h2, hnewEdges_unmated s hs]
          verts_nonempty := fun C' hC' => by
            simp only [attachFace, hb, hbrest, hv] at hC'
            change C' ∈ L' at hC'; dsimp [L'] at hC'
            simp only [List.mem_append, List.mem_cons] at hC'
            rcases hC' with hc | (rfl | hn)
            · exact hS.verts_nonempty C' (by simp [hc])
            · exact ⟨s0, Finset.mem_union_right _ (by simp)⟩
            · simp only [newVerts, List.mem_ofFn] at hn
              rcases hn with ⟨r, rfl⟩; exact Finset.singleton_nonempty _
          verts_disjoint := by
            have heq : (attachFace j hj S).closedVerts ++ (attachFace j hj S).openVerts = L' := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [heq]; exact hdisj_L'
          verts_cover := fun c => by
            simp only [attachFace, hb, hbrest, hv, Finset.mem_insert]
            constructor
            · rintro (hcj | hco)
              · rcases hface_cover c hcj with rfl | rfl | ⟨X, hX, hcX⟩
                · exact ⟨v0 ∪ {s0, slast}, by simp [s0, slast], Finset.mem_union_right _ (by simp)⟩
                · exact ⟨v0 ∪ {s0, slast}, by simp [s0, slast], Finset.mem_union_right _ (by simp)⟩
                · exact ⟨X, by simp [newVerts] at hX; simp [hX], hcX⟩
              · rcases (hS.verts_cover c).mp hco with ⟨C, hC, hcC⟩
                rcases hsub C hC with ⟨C', hC', hCC'⟩
                exact ⟨C', hC', hCC' hcC⟩
            · rintro ⟨C', hC', hc'⟩
              change C' ∈ L' at hC'; dsimp [L'] at hC'
              simp only [List.mem_append, List.mem_cons] at hC'
              rcases hC' with hc | (rfl | hn)
              · exact Or.inr ((hS.verts_cover c).mpr ⟨C', by simp [hc], hc'⟩)
              · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc'
                rcases hc' with hv0 | rfl | rfl
                · exact Or.inr ((hS.verts_cover c).mpr ⟨v0, by rw [hv]; simp, hv0⟩)
                · exact Or.inl rfl
                · exact Or.inl rfl
              · simp only [newVerts, List.mem_ofFn] at hn
                rcases hn with ⟨r, rfl⟩
                simp only [Finset.mem_singleton] at hc'
                rw [hc']; exact Or.inl rfl
          boundary_corners := by
            intro k
            have hk : k.val < t j - 1 := by simpa [attachFace, hb, hbrest, hv, newEdges] using k.isLt
            have hget : (attachFace j hj S).boundary[k.val] =
                (⟨j, ⟨k.val + 1, by omega⟩⟩, true) := by
              have h_b : (attachFace j hj S).boundary = newEdges := by dsimp only [attachFace]; rw [hb, hbrest, hv]
              simp only [h_b, newEdges, List.getElem_ofFn]
            have hopen_eq : (attachFace j hj S).openVerts = (v0 ∪ {s0, slast}) :: newVerts := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            have hblen : (attachFace j hj S).boundary.length = t j - 1 := by
              simp [attachFace, hb, hbrest, hv, newEdges]
            change edgeStart ht_pos (attachFace j hj S).boundary[k.val] ∈ _ ∧
              edgeEnd ht_pos (attachFace j hj S).boundary[k.val] ∈ _
            rw [hget]
            constructor
            · rw [hnewEdge_start ⟨k.val, hk⟩]
              simp only [hopen_eq]
              rcases k with ⟨kv, hkv⟩
              dsimp only at hk ⊢
              cases kv with
              | zero =>
                simp only [List.getElem_cons_zero]
                exact Finset.mem_union_right _ (by simp [s0])
              | succ k' =>
                simp only [List.getElem_cons_succ, newVerts, List.getElem_ofFn, Finset.mem_singleton]
            · rw [hnewEdge_end ⟨k.val, hk⟩]
              simp only [hopen_eq, hblen]
              by_cases hlast : k.val + 1 < t j - 1
              · have hm : (k.val + 1) % (t j - 1) = k.val + 1 := Nat.mod_eq_of_lt hlast
                simp only [hm, List.getElem_cons_succ, newVerts, List.getElem_ofFn, Finset.mem_singleton]
              · have heq : k.val + 1 = t j - 1 := by omega
                have hm : (k.val + 1) % (t j - 1) = 0 := by rw [heq, Nat.mod_self]
                simp only [hm, List.getElem_cons_zero]
                exact Finset.mem_union_right _ (by simp [slast, heq])
          m2_respects := by
            have hL'_eq : (attachFace j hj S).closedVerts ++ (attachFace j hj S).openVerts = L' := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_m : (attachFace j hj S).mate = glueMate S.mate b0.1 s0 := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_f : (attachFace j hj S).flip = glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false) := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [hL'_eq, h_m, h_f]
            exact m2_respects_glue ht_pos S hS b0 (s0, true) false hu0 hs0_unmated L' hdisj_L' hsub
                (fun C' hC' => by
                  simp only [Bool.false_eq_true, ↓reduceIte, hs0_end]
                  exact ⟨fun h => by
                      rw [huniq _ C' hC' (Finset.mem_union_left _ hbc0.1) h]
                      exact Finset.mem_union_right _ (by simp),
                    fun h => by
                      rw [huniq _ C' hC' (Finset.mem_union_right _ (by simp)) h]
                      exact Finset.mem_union_left _ hbc0.1⟩)
                (fun C' hC' => by
                  simp only [Bool.false_eq_true, ↓reduceIte, hs0_start]
                  exact ⟨fun h => by
                      rw [huniq _ C' hC' (Finset.mem_union_left _ hbc0.2) h]
                      exact Finset.mem_union_right _ (by simp),
                    fun h => by
                      rw [huniq _ C' hC' (Finset.mem_union_right _ (by simp)) h]
                      exact Finset.mem_union_left _ hbc0.2⟩)
          verts_orbit := by
            intro C' hC' c₁ h1 c₂ h2
            simp only [attachFace, hb, hbrest, hv] at hC' ⊢
            change C' ∈ L' at hC'; dsimp [L'] at hC'
            simp only [List.mem_append, List.mem_cons] at hC'
            rcases hC' with hc | (rfl | hn)
            · exact sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                (hS.verts_orbit C' (by simp [hc]) c₁ h1 c₂ h2)
            · have hA : ∀ x ∈ v0, ∀ y ∈ v0, SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                  (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x y :=
                fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                  (hS.verts_orbit v0 (by rw [hv]; simp) x hx y hy)
              have hs0_in : ∀ x ∈ v0 ∪ {s0, slast},
                  SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                    (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x (edgeStart ht_pos b0) := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with hv0 | rfl | rfl
                · exact hA x hv0 _ hbc0.1
                · exact sameCornerOrbit_symm ht_pos hmate_s hflip_s
                    (Relation.ReflTransGen.single (by
                      simpa [hs0_end] using cornerStep_glue_start ht_pos S.mate S.flip b0 (s0, true) false))
                · exact Relation.ReflTransGen.trans
                    (sameCornerOrbit_symm ht_pos hmate_s hflip_s
                      (Relation.ReflTransGen.single (by
                        simpa [hs0_start] using cornerStep_glue_end ht_pos S.mate S.flip b0 (s0, true) false)))
                    (hA _ hbc0.2 _ hbc0.1)
              exact Relation.ReflTransGen.trans (hs0_in c₁ h1)
                (sameCornerOrbit_symm ht_pos hmate_s hflip_s (hs0_in c₂ h2))
            · simp only [newVerts, List.mem_ofFn] at hn
              rcases hn with ⟨r, rfl⟩
              simp only [Finset.mem_singleton] at h1 h2
              rw [h1, h2]; exact Relation.ReflTransGen.refl
          used_connected := by simpa [attachFace, hb, hbrest, hv] using hconn
        }
    | cons b1 brest' =>
      -- Case L ≥ 2
      rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, vrest⟩⟩
      · have := hS.len_eq; rw [hb, hbrest, hv] at this; simp at this
      · have := hS.len_eq; rw [hb, hbrest, hv] at this; simp at this
      · have hlen_rest : vrest.length = brest'.length := by
          have := hS.len_eq; rw [hb, hbrest, hv] at this; simpa using this
        have hbc := hS.boundary_corners
        have hb0c : edgeStart ht_pos b0 ∈ v0 ∧ edgeEnd ht_pos b0 ∈ v1 := by
          have h0 := hbc ⟨0, by rw [hb, hbrest]; simp⟩
          simp only [hb, hbrest, hv, List.getElem_cons_zero, List.length_cons] at h0
          simpa [Nat.mod_eq_of_lt (by omega : 1 < brest'.length + 2)] using h0
        let L' := S.closedVerts ++ ((v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: vrest))
        have hperm0 : (S.closedVerts ++ S.openVerts).Perm (v0 :: v1 :: (S.closedVerts ++ vrest)) := by
          rw [hv]; refine List.perm_append_comm.trans ?_; simp only [List.cons_append]
          exact List.Perm.cons v0 (List.Perm.cons v1 List.perm_append_comm)
        have hdisj_old : (v0 :: v1 :: (S.closedVerts ++ vrest)).Pairwise Disjoint :=
          hS.verts_disjoint.perm hperm0 (fun h => h.symm)
        have hdisj_L' : L'.Pairwise Disjoint := by
          have hD : ((v0 ∪ {s0}) :: (v1 ∪ {slast}) :: (newVerts ++ (S.closedVerts ++ vrest))).Pairwise Disjoint := by
            have hv0_disj := (List.pairwise_cons.mp hdisj_old).1
            have hv1_disj := (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_old).2).1
            have hrest_disj := (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_old).2).2
            rw [List.pairwise_cons]
            refine ⟨?_, ?_⟩
            · intro X hX
              simp only [List.mem_cons, List.mem_append] at hX
              rcases hX with rfl | hn | hr
              · exact Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_union_right.mpr
                    ⟨hv0_disj v1 (by simp),
                     Finset.disjoint_singleton_right.mpr (hj_not_in_C v0 (by rw [hv]; simp) _)⟩,
                   Finset.disjoint_singleton_left.mpr (by
                     simp only [Finset.mem_union, Finset.mem_singleton, not_or]
                     exact ⟨hj_not_in_C v1 (by rw [hv]; simp) _, hs0_ne_slast⟩)⟩
              · exact Finset.disjoint_union_left.mpr
                  ⟨hnew_disj_old v0 (by rw [hv]; simp) X hn,
                   Finset.disjoint_singleton_left.mpr (hnew_s0_disj X hn)⟩
              · have hXold : X ∈ S.closedVerts ++ S.openVerts := by
                  rcases hr with hc | hvr
                  · exact List.mem_append_left _ hc
                  · exact List.mem_append_right _ (by rw [hv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvr))
                exact Finset.disjoint_union_left.mpr
                  ⟨hv0_disj X (List.mem_cons_of_mem _ (List.mem_append.mpr hr)),
                   Finset.disjoint_singleton_left.mpr (hj_not_in_C X hXold _)⟩
            · rw [List.pairwise_cons]
              refine ⟨?_, ?_⟩
              · intro X hX
                simp only [List.mem_append] at hX
                rcases hX with hn | hr
                · exact Finset.disjoint_union_left.mpr
                    ⟨hnew_disj_old v1 (by rw [hv]; simp) X hn,
                     Finset.disjoint_singleton_left.mpr (hnew_slast_disj X hn)⟩
                · have hXold : X ∈ S.closedVerts ++ S.openVerts := by
                    rcases hr with hc | hvr
                    · exact List.mem_append_left _ hc
                    · exact List.mem_append_right _ (by rw [hv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvr))
                  exact Finset.disjoint_union_left.mpr
                    ⟨hv1_disj X (List.mem_append.mpr hr),
                     Finset.disjoint_singleton_left.mpr (hj_not_in_C X hXold _)⟩
              · rw [List.pairwise_append]
                refine ⟨hnew_pairwise, hrest_disj, fun X hX C hC => ?_⟩
                have hCold : C ∈ S.closedVerts ++ S.openVerts := by
                  simp only [List.mem_append] at hC; rcases hC with hc | hvr
                  · simp [hc]
                  · rw [hv]; simp [hvr]
                exact (hnew_disj_old C hCold X hX).symm
          have hp : ((v0 ∪ {s0}) :: (v1 ∪ {slast}) :: (newVerts ++ (S.closedVerts ++ vrest))).Perm L' := by
            have p1 : ((v0 ∪ {s0}) :: (v1 ∪ {slast}) :: (newVerts ++ (S.closedVerts ++ vrest))).Perm
                ((v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: (S.closedVerts ++ vrest))) :=
              List.Perm.cons _ List.perm_middle.symm
            have p2 : ((v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: (S.closedVerts ++ vrest))).Perm
                ((v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: (vrest ++ S.closedVerts))) :=
              List.Perm.cons _ (List.Perm.append_left _ (List.Perm.cons _ List.perm_append_comm))
            have p3 : ((v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: (vrest ++ S.closedVerts))).Perm
                (S.closedVerts ++ (v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: vrest)) := by
              have := (List.perm_append_comm (l₁ := S.closedVerts)
                (l₂ := (v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: vrest))).symm
              simpa [List.cons_append, List.append_assoc] using this
            exact p1.trans (p2.trans p3)
          exact hD.perm hp (fun h => h.symm)
        have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' := by
          intro C hC
          have hC' := hperm0.subset hC
          simp only [List.mem_cons, List.mem_append] at hC'
          rcases hC' with h0 | h1 | hc | hvr
          · rw [h0]; exact ⟨v0 ∪ {s0}, by dsimp [L']; simp, Finset.subset_union_left⟩
          · rw [h1]; exact ⟨v1 ∪ {slast}, by dsimp [L']; simp, Finset.subset_union_left⟩
          · exact ⟨C, by dsimp [L']; simp [hc], Finset.Subset.rfl⟩
          · exact ⟨C, by dsimp [L']; simp [hvr], Finset.Subset.rfl⟩
        have huniq0 : ∀ x C', C' ∈ L' → x ∈ v0 ∪ {s0} → x ∈ C' → C' = v0 ∪ {s0} :=
          fun _ C' hC' hx hx' =>
            pairwise_disjoint_mem_eq hdisj_L' hC' (show v0 ∪ {s0} ∈ L' by dsimp [L']; simp) hx' hx
        have huniq1 : ∀ x C', C' ∈ L' → x ∈ v1 ∪ {slast} → x ∈ C' → C' = v1 ∪ {slast} :=
          fun _ C' hC' hx hx' =>
            pairwise_disjoint_mem_eq hdisj_L' hC' (show v1 ∪ {slast} ∈ L' by dsimp [L']; simp) hx' hx
        refine {
          len_eq := by simp [attachFace, hb, hbrest, hv, newEdges, newVerts, hlen_rest]; omega
          mate_symm := by simpa [attachFace, hb, hbrest, hv] using hmate_s
          mate_irrefl := by simpa [attachFace, hb, hbrest, hv] using glueMate_irrefl hb0_ne_s0 hS.mate_irrefl
          flip_symm := by simpa [attachFace, hb, hbrest, hv] using hflip_s
          used_partition := fun s => by
            have h_uf : (attachFace j hj S).usedFaces = insert j S.usedFaces := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_m : (attachFace j hj S).mate = glueMate S.mate b0.1 s0 := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_b : (attachFace j hj S).boundary = newEdges ++ (b1 :: brest') := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [h_uf, h_m, h_b, Finset.mem_insert]
            by_cases hs0' : s = s0
            · subst hs0'; simp [glueMate, hb0_ne_s0.symm, s0]
            · by_cases hb0' : s = b0.1
              · subst hb0'; simp [glueMate, hb0_used]
              · simp only [glueMate, hb0', hs0', ↓reduceIte]
                by_cases hsj : s.1 = j
                · rcases hface_partition s hsj with rfl | hmem
                  · exact absurd rfl hs0'
                  · simp [hsj, hmem]
                · rw [hS.used_partition s, hb, hbrest]
                  have hnot : s ∉ newEdges.map Prod.fst := by
                    simp only [newEdges, List.map_ofFn, List.mem_ofFn]
                    rintro ⟨r, hr'⟩; exact hsj (by rw [← hr']; rfl)
                  simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append,
                    hb0', hsj, hnot, false_or]
          boundary_nodup := by
            have hbeq : (attachFace j hj S).boundary = newEdges ++ (b1 :: brest') := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [hbeq, List.map_append, List.nodup_append]
            have hnd := hS.boundary_nodup; rw [hb, hbrest, List.map_cons, List.nodup_cons] at hnd
            refine ⟨hnewEdges_nodup, hnd.2, fun a ha b hb' hab => ?_⟩
            subst hab
            have ha_in : a ∈ S.boundary.map Prod.fst := by
              rw [hb, hbrest, List.map_cons]; exact List.mem_cons_of_mem _ hb'
            exact hnewEdges_not_old a ha ((hS.used_partition a).mpr (Or.inr ha_in))
          boundary_unmated := fun s hs => by
            have hbeq : (attachFace j hj S).boundary = newEdges ++ (b1 :: brest') := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [hbeq, List.map_append, List.mem_append] at hs
            have hmeq : (attachFace j hj S).mate = glueMate S.mate b0.1 s0 := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [hmeq]
            have hnd := hS.boundary_nodup; rw [hb, hbrest, List.map_cons, List.nodup_cons] at hnd
            rcases hs with hnew | hold
            · have h1 : s ≠ b0.1 := fun h => hnewEdges_not_old s hnew (h ▸ hb0_used)
              have h2 : s ≠ s0 := fun h => hnewEdges_not_s0 (h ▸ hnew)
              simp [glueMate, h1, h2, hnewEdges_unmated s hnew]
            · have hold' : s ∈ (b1 :: brest').map Prod.fst := hold
              have h1 : s ≠ b0.1 := fun h => hnd.1 (h ▸ hold')
              have hs_in : s ∈ S.boundary.map Prod.fst := by rw [hb, hbrest, List.map_cons]; exact List.mem_cons_of_mem _ hold'
              have hs_used : s.1 ∈ S.usedFaces := (hS.used_partition s).mpr (Or.inr hs_in)
              have h2 : s ≠ s0 := fun h => hunused (by have := hs_used; rw [h] at this; exact this)
              simp [glueMate, h1, h2, hS.boundary_unmated s hs_in]
          verts_nonempty := fun C' hC' => by
            simp only [attachFace, hb, hbrest, hv] at hC'
            change C' ∈ L' at hC'; dsimp [L'] at hC'
            simp only [List.mem_append, List.mem_cons] at hC'
            rcases hC' with hc | rfl | hn | rfl | hr
            · exact hS.verts_nonempty C' (by simp [hc])
            · exact ⟨s0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
            · simp only [newVerts, List.mem_ofFn] at hn; rcases hn with ⟨r, rfl⟩; exact Finset.singleton_nonempty _
            · exact ⟨slast, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
            · exact hS.verts_nonempty C' (by rw [hv]; simp [hr])
          verts_disjoint := by
            have heq : (attachFace j hj S).closedVerts ++ (attachFace j hj S).openVerts = L' := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [heq]; exact hdisj_L'
          verts_cover := fun c => by
            simp only [attachFace, hb, hbrest, hv, Finset.mem_insert]
            constructor
            · rintro (hcj | hco)
              · rcases hface_cover c hcj with rfl | rfl | ⟨X, hX, hcX⟩
                · exact ⟨v0 ∪ {s0}, by simp [s0], Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
                · exact ⟨v1 ∪ {slast}, by simp [slast], Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
                · exact ⟨X, by simp [newVerts] at hX; simp [hX], hcX⟩
              · rcases (hS.verts_cover c).mp hco with ⟨C, hC, hcC⟩
                rcases hsub C hC with ⟨C', hC', hCC'⟩
                exact ⟨C', hC', hCC' hcC⟩
            · rintro ⟨C', hC', hc'⟩
              change C' ∈ L' at hC'; dsimp [L'] at hC'
              simp only [List.mem_append, List.mem_cons] at hC'
              rcases hC' with hc | rfl | hn | rfl | hr
              · exact Or.inr ((hS.verts_cover c).mpr ⟨C', by simp [hc], hc'⟩)
              · simp only [Finset.mem_union, Finset.mem_singleton] at hc'
                rcases hc' with hv0 | rfl
                · exact Or.inr ((hS.verts_cover c).mpr ⟨v0, by rw [hv]; simp, hv0⟩)
                · exact Or.inl rfl
              · simp only [newVerts, List.mem_ofFn] at hn; rcases hn with ⟨r, rfl⟩
                simp only [Finset.mem_singleton] at hc'; rw [hc']; exact Or.inl rfl
              · simp only [Finset.mem_union, Finset.mem_singleton] at hc'
                rcases hc' with hv1 | rfl
                · exact Or.inr ((hS.verts_cover c).mpr ⟨v1, by rw [hv]; simp, hv1⟩)
                · exact Or.inl rfl
              · exact Or.inr ((hS.verts_cover c).mpr ⟨C', by rw [hv]; simp [hr], hc'⟩)
          boundary_corners := by
            intro k
            have h_b : (attachFace j hj S).boundary = newEdges ++ (b1 :: brest') := by dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_o : (attachFace j hj S).openVerts = (v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: vrest) := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            rcases k with ⟨kv, hkv⟩
            have hblen : (attachFace j hj S).boundary.length = (t j - 1) + (brest'.length + 1) := by
              rw [h_b]; simp [newEdges]
            have holen : (attachFace j hj S).openVerts.length = (t j - 1) + (brest'.length + 1) := by
              rw [h_o]; simp [newVerts, hlen_rest]; omega
            have hk : kv < (t j - 1) + (brest'.length + 1) := by omega
            have hstart_eq : (attachFace j hj S).boundary[kv]'hkv = (newEdges ++ (b1 :: brest'))[kv]'(by rw [← h_b]; exact hkv) := by
              congr 1
            have hopen_eq : ∀ i (hi : i < (attachFace j hj S).openVerts.length),
                (attachFace j hj S).openVerts[i]'hi =
                  ((v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: vrest))[i]'(by rw [← h_o]; exact hi) := by
              intro i hi; congr 1
            have h1_idx : kv < (attachFace j hj S).openVerts.length := by omega
            have h2_idx : (kv + 1) % (attachFace j hj S).boundary.length < (attachFace j hj S).openVerts.length := by
              rw [hblen, holen]; exact Nat.mod_lt _ (by omega)
            show edgeStart ht_pos ((attachFace j hj S).boundary.get ⟨kv, hkv⟩) ∈
                ((attachFace j hj S).openVerts.get ⟨kv, h1_idx⟩) ∧
              edgeEnd ht_pos ((attachFace j hj S).boundary.get ⟨kv, hkv⟩) ∈
                ((attachFace j hj S).openVerts.get ⟨(kv + 1) % (attachFace j hj S).boundary.length, h2_idx⟩)
            simp only [List.get_eq_getElem]
            rw [hstart_eq, hopen_eq kv h1_idx, hopen_eq _ h2_idx]
            simp only [hblen]
            have hblen' : (newEdges ++ (b1 :: brest')).length = (t j - 1) + (brest'.length + 1) := by
              simp [newEdges]
            have holen' : ((v0 ∪ {s0}) :: (newVerts ++ (v1 ∪ {slast}) :: vrest)).length =
                (t j - 1) + (brest'.length + 1) := by
              simp [newVerts, hlen_rest]; omega
            by_cases hnew : kv < t j - 1
            · have hk_edge : GetElem.getElem (newEdges ++ (b1 :: brest')) kv (by rw [hblen']; omega) =
                  (⟨j, ⟨kv + 1, by omega⟩⟩, true) := by
                rw [List.getElem_append_left (by simp [newEdges]; omega)]
                simp [newEdges]
              rw [hk_edge]
              constructor
              · rw [hnewEdge_start ⟨kv, hnew⟩]
                cases kv with
                | zero =>
                  simp only [List.getElem_cons_zero]
                  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
                | succ kv' =>
                  simp only [List.getElem_cons_succ]
                  rw [List.getElem_append_left (by simp [newVerts]; omega)]
                  simp [newVerts]
              · rw [hnewEdge_end ⟨kv, hnew⟩]
                have hm : (kv + 1) % ((t j - 1) + (brest'.length + 1)) = kv + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                simp only [hm, List.getElem_cons_succ]
                by_cases hmid : kv < t j - 2
                · rw [List.getElem_append_left (by simp [newVerts]; omega)]
                  simp [newVerts]
                · have heq : kv = t j - 2 := by omega
                  rw [List.getElem_append_right (by simp [newVerts]; omega)]
                  have hidx : kv - newVerts.length = 0 := by simp [newVerts]; omega
                  simp only [hidx, List.getElem_cons_zero]
                  exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by
                    dsimp only [slast]
                    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))))
            · let idx := kv - (t j - 1)
              have hidx_lt : idx < brest'.length + 1 := by omega
              have hk_edge : GetElem.getElem (newEdges ++ (b1 :: brest')) kv (by rw [hblen']; omega) =
                  GetElem.getElem (b1 :: brest') idx hidx_lt := by
                rw [List.getElem_append_right (by simp [newEdges]; omega)]
                simp [newEdges, idx]
              have horig := hbc ⟨idx + 1, by rw [hb, hbrest]; simp; omega⟩
              simp only [hb, hbrest, hv, List.getElem_cons_succ, List.length_cons] at horig
              rw [hk_edge]
              constructor
              · have hstart : edgeStart ht_pos (GetElem.getElem (b1 :: brest') idx hidx_lt) ∈
                    (GetElem.getElem (v1 :: vrest) idx (by simp [hlen_rest]; omega)) := by
                  exact horig.1
                cases kv with
                | zero => omega
                | succ kv' =>
                  simp only [List.getElem_cons_succ]
                  rw [List.getElem_append_right (by simp [newVerts]; omega)]
                  have hvidx : kv' - newVerts.length = idx := by simp [newVerts, idx]; omega
                  simp only [hvidx]
                  by_cases h0 : idx = 0
                  · have h1' : edgeStart ht_pos b1 ∈ v1 := by simpa [h0] using hstart
                    simpa [h0] using Finset.mem_union_left ({slast} : Finset (Side t)) h1'
                  · obtain ⟨idx', hidx'⟩ := Nat.exists_eq_succ_of_ne_zero h0
                    have h_s : edgeStart ht_pos (GetElem.getElem brest' idx' (by omega)) ∈
                        GetElem.getElem vrest idx' (by omega) := by
                      simpa [hidx'] using hstart
                    simpa [hidx'] using h_s
              · by_cases hlast : idx + 1 < brest'.length + 1
                · have hm : (kv + 1) % ((t j - 1) + (brest'.length + 1)) = kv + 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hm2 : (idx + 1 + 1) % (brest'.length + 2) = idx + 2 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hend : edgeEnd ht_pos (GetElem.getElem (b1 :: brest') idx hidx_lt) ∈ (GetElem.getElem vrest idx (by omega)) := by
                    simp only [hm2, List.getElem_cons_succ] at horig
                    exact horig.2
                  simp only [hm, List.getElem_cons_succ]
                  rw [List.getElem_append_right (by simp [newVerts]; omega)]
                  have hvidx : kv - newVerts.length = idx + 1 := by simp [newVerts, idx]; omega
                  simp only [hvidx, List.getElem_cons_succ]
                  exact hend
                · have hidx_last : idx = brest'.length := by omega
                  have hm : (kv + 1) % ((t j - 1) + (brest'.length + 1)) = 0 := by
                    have : kv + 1 = (t j - 1) + (brest'.length + 1) := by omega
                    rw [this, Nat.mod_self]
                  have hm2 : (idx + 1 + 1) % (brest'.length + 2) = 0 := by
                    have : idx + 1 + 1 = brest'.length + 2 := by omega
                    rw [this, Nat.mod_self]
                  have hend : edgeEnd ht_pos (GetElem.getElem (b1 :: brest') idx hidx_lt) ∈ v0 := by
                    simp only [hm2, List.getElem_cons_zero] at horig
                    exact horig.2
                  simp only [hm, List.getElem_cons_zero]
                  exact Finset.mem_union_left _ hend
          m2_respects := by
            have hL'_eq : (attachFace j hj S).closedVerts ++ (attachFace j hj S).openVerts = L' := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_m : (attachFace j hj S).mate = glueMate S.mate b0.1 s0 := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            have h_f : (attachFace j hj S).flip = glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false) := by
              dsimp only [attachFace]; rw [hb, hbrest, hv]
            rw [hL'_eq, h_m, h_f]
            exact m2_respects_glue ht_pos S hS b0 (s0, true) false hu0 hs0_unmated L' hdisj_L' hsub
                (fun C' hC' => by
                  simp only [Bool.false_eq_true, ↓reduceIte, hs0_end]
                  exact ⟨fun h => by
                      rw [huniq0 _ C' hC' (Finset.mem_union_left _ hb0c.1) h]
                      exact Finset.mem_union_right _ (Finset.mem_singleton_self _),
                    fun h => by
                      rw [huniq0 _ C' hC' (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h]
                      exact Finset.mem_union_left _ hb0c.1⟩)
                (fun C' hC' => by
                  simp only [Bool.false_eq_true, ↓reduceIte, hs0_start]
                  exact ⟨fun h => by
                      rw [huniq1 _ C' hC' (Finset.mem_union_left _ hb0c.2) h]
                      exact Finset.mem_union_right _ (Finset.mem_singleton_self _),
                    fun h => by
                      rw [huniq1 _ C' hC' (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h]
                      exact Finset.mem_union_left _ hb0c.2⟩)
          verts_orbit := by
            intro C' hC' c₁ h1 c₂ h2
            simp only [attachFace, hb, hbrest, hv] at hC' ⊢
            change C' ∈ L' at hC'; dsimp [L'] at hC'
            simp only [List.mem_append, List.mem_cons] at hC'
            rcases hC' with hc | rfl | hn | rfl | hr
            · exact sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                (hS.verts_orbit C' (by simp [hc]) c₁ h1 c₂ h2)
            · have hA : ∀ x ∈ v0, ∀ y ∈ v0, SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                  (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x y :=
                fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                  (hS.verts_orbit v0 (by rw [hv]; simp) x hx y hy)
              have hstep := Relation.ReflTransGen.single
                (by simpa [hs0_end] using cornerStep_glue_start ht_pos S.mate S.flip b0 (s0, true) false)
              exact orbit_union_of_link ht_pos hmate_s hflip_s hA
                (fun x hx y hy => by simp at hx hy; rw [hx, hy]; exact Relation.ReflTransGen.refl)
                hb0c.1 (Finset.mem_singleton_self _) hstep c₁ h1 c₂ h2
            · simp only [newVerts, List.mem_ofFn] at hn; rcases hn with ⟨r, rfl⟩
              simp only [Finset.mem_singleton] at h1 h2; rw [h1, h2]; exact Relation.ReflTransGen.refl
            · have hA : ∀ x ∈ v1, ∀ y ∈ v1, SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0) (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x y :=
                fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                  (hS.verts_orbit v1 (by rw [hv]; simp) x hx y hy)
              have hstep := Relation.ReflTransGen.single
                (by simpa [hs0_start] using cornerStep_glue_end ht_pos S.mate S.flip b0 (s0, true) false)
              exact orbit_union_of_link ht_pos hmate_s hflip_s hA
                (fun x hx y hy => by simp at hx hy; rw [hx, hy]; exact Relation.ReflTransGen.refl)
                hb0c.2 (Finset.mem_singleton_self _) hstep c₁ h1 c₂ h2
            · exact sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                (hS.verts_orbit C' (by rw [hv]; simp [hr]) c₁ h1 c₂ h2)
          used_connected := by simpa [attachFace, hb, hbrest, hv] using hconn
        }

/-! ### 6c. `ATTACH_MONOGON`, `ATTACH_MONOGON_CLOSE`, `CROSS_NONADJ`, and exact conservation laws -/

/-- `ATTACH_MONOGON j` at `boundary[0]` for an unused face `j` with `t j = 1` and `2 ≤ L`. -/
def attachMonogon {m : ℕ} {t : Fin m → ℕ} (j : Fin m) (hj : t j = 1) (S : OnlineState t) :
    OnlineState t :=
  let s0 : Side t := ⟨j, ⟨0, by omega⟩⟩
  match S.boundary, S.openVerts with
  | b0 :: brest, v0 :: v1 :: vrest =>
    { usedFaces   := insert j S.usedFaces
      mate        := glueMate S.mate b0.1 s0
      flip        := glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)
      boundary    := brest
      openVerts   := (v0 ∪ v1 ∪ {s0}) :: vrest
      closedVerts := S.closedVerts }
  | _, _ => S

/-- `ATTACH_MONOGON_CLOSE j` for an unused face `j` with `t j = 1` and `L = 1`. -/
def attachMonogonClose {m : ℕ} {t : Fin m → ℕ} (j : Fin m) (hj : t j = 1) (S : OnlineState t) :
    OnlineState t :=
  let s0 : Side t := ⟨j, ⟨0, by omega⟩⟩
  match S.boundary, S.openVerts with
  | [b0], [v0] =>
    { usedFaces   := insert j S.usedFaces
      mate        := glueMate S.mate b0.1 s0
      flip        := glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)
      boundary    := []
      openVerts   := []
      closedVerts := (v0 ∪ {s0}) :: S.closedVerts }
  | _, _ => S

/-- `CROSS_NONADJ p`: Glue `boundary[0]` and `boundary[p+1]` twisted (`1 ≤ p`, `p + 2 < L`). -/
def crossNonAdj {m : ℕ} {t : Fin m → ℕ} (p : ℕ) (S : OnlineState t) : OnlineState t :=
  if h : 1 ≤ p ∧ p + 2 < S.boundary.length ∧ S.openVerts.length = S.boundary.length then
    let b0   := S.boundary[0]'(by omega)
    let arc1 := (S.boundary.drop 1).take p
    let bj   := S.boundary[p + 1]'(by omega)
    let arc2 := S.boundary.drop (p + 2)
    let v0   := S.openVerts[0]'(by omega)
    let v1   := S.openVerts[1]'(by omega)
    let ov1  := (S.openVerts.drop 2).take (p - 1)
    let vj   := S.openVerts[p + 1]'(by omega)
    let vj1  := S.openVerts[p + 2]'(by omega)
    let ov2  := S.openVerts.drop (p + 3)
    { usedFaces   := S.usedFaces
      mate        := glueMate S.mate b0.1 bj.1
      flip        := glueFlipFn S.flip b0.1 bj.1 (glueFlip b0 bj true)
      boundary    := arc1.reverse.map flipEdge ++ arc2
      openVerts   := ((v0 ∪ vj) :: ov1.reverse) ++ ((v1 ∪ vj1) :: ov2)
      closedVerts := S.closedVerts }
  else S

/-- Exact sum conservation law:
    `(closedVerts.map card).sum + (openVerts.map card).sum = ∑ j ∈ usedFaces, t j`. -/
lemma OnlineState.sum_cards_eq {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) :
    (S.closedVerts.map Finset.card).sum + (S.openVerts.map Finset.card).sum =
      ∑ j ∈ S.usedFaces, t j := by
  have hsum_fold : ∀ L : List (Finset (Side t)), L.Pairwise Disjoint →
      (L.foldr (· ∪ ·) ∅).card = (L.map Finset.card).sum := by
    intro L hD
    induction L with
    | nil => simp
    | cons A rest ih =>
      rw [List.pairwise_cons] at hD
      have hdisj : Disjoint A (rest.foldr (· ∪ ·) ∅) := by
        have hsub : ∀ rs : List (Finset (Side t)), (∀ X ∈ rs, Disjoint A X) →
            Disjoint A (rs.foldr (· ∪ ·) ∅) := by
          intro rs hrs
          induction rs with
          | nil => simp
          | cons B rs' ihr =>
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hrs B (by simp), ihr (fun X hX => hrs X (by simp [hX]))⟩
        exact hsub rest hD.1
      simp only [List.foldr_cons, List.map_cons, List.sum_cons,
        Finset.card_union_of_disjoint hdisj, ih hD.2]
  have hmem_fold : ∀ (L : List (Finset (Side t))) (c : Side t),
      c ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ L, c ∈ C := by
    intro L c
    induction L with
    | nil => simp
    | cons A rest ih => simp [Finset.mem_union, ih]
  have heq : (S.closedVerts ++ S.openVerts).foldr (· ∪ ·) ∅ =
      Finset.univ.filter (fun c : Side t => c.1 ∈ S.usedFaces) := by
    ext c; rw [hmem_fold, Finset.mem_filter]; simp [hS.verts_cover c]
  have hcard_filter : (Finset.univ.filter (fun c : Side t => c.1 ∈ S.usedFaces)).card =
      ∑ j ∈ S.usedFaces, t j := by
    have : Finset.univ.filter (fun c : Side t => c.1 ∈ S.usedFaces) =
        S.usedFaces.sigma (fun j => (Finset.univ : Finset (Fin (t j)))) := by
      ext ⟨j, r⟩; simp
    rw [this, Finset.card_sigma]; simp
  calc (S.closedVerts.map Finset.card).sum + (S.openVerts.map Finset.card).sum
      = ((S.closedVerts ++ S.openVerts).map Finset.card).sum := by simp [List.map_append]
    _ = ((S.closedVerts ++ S.openVerts).foldr (· ∪ ·) ∅).card :=
          (hsum_fold _ hS.verts_disjoint).symm
    _ = ∑ j ∈ S.usedFaces, t j := by rw [heq, hcard_filter]

/-! ### 6d. `ATTACH_MONOGON_VALID`, `NOT_ISORIENTABLE`, `Theorem 3A`, and `realizes_n1`/`realizes_m1` -/

/-- A `FlagMap` is orientable if its flag graph admits a bipartite 2-coloring. -/
def IsOrientable {e : ℕ} (M : FlagMap e) : Prop :=
  ∃ side : Flag e → Bool, ∀ i a, side (M.move i a) ≠ side a

lemma isOrientable_dual {e : ℕ} (M : FlagMap e) :
    IsOrientable (dual M) ↔ IsOrientable M := by
  constructor
  · rintro ⟨side, hs⟩
    refine ⟨side, fun i a => ?_⟩
    fin_cases i
    · simpa [dual] using hs 2 a
    · simpa [dual] using hs 1 a
    · simpa [dual] using hs 0 a
  · rintro ⟨side, hs⟩
    refine ⟨side, fun i a => ?_⟩
    fin_cases i
    · simpa [dual] using hs 2 a
    · simpa [dual] using hs 1 a
    · simpa [dual] using hs 0 a

/-- Single step in the orientation-reversing (canonical parity-flipping) subgraph:
    all `hm0`, `hm1`, and untwisted `m2` edges (`flip = true`). -/
def FlipTrueStep {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool) (x y : HFlag t) : Prop :=
  hm0 x = y ∨ hm1 ht_pos x = y ∨ (∃ s', mate x.1 = some s' ∧ flip x.1 = true ∧ (s', !x.2) = y)

lemma flipTrueStep_parity {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool)
    (side : HFlag t → Bool)
    (h0 : ∀ x, side (hm0 x) ≠ side x)
    (h1 : ∀ x, side (hm1 ht_pos x) ≠ side x)
    (h2 : ∀ s s' b, mate s = some s' → flip s = true → side (s', !b) ≠ side (s, b))
    {x y : HFlag t}
    (hpath : Relation.ReflTransGen (FlipTrueStep ht_pos mate flip) x y) :
    side y = xor (side x) (xor x.2 y.2) := by
  induction hpath with
  | refl => cases side x <;> cases x.2 <;> rfl
  | @tail y z _ hstep ih =>
    have hflip : side z = !side y ∧ z.2 = !y.2 := by
      rcases hstep with rfl | rfl | ⟨s', hm, hf, rfl⟩
      · refine ⟨?_, rfl⟩
        have := h0 y; cases hsy : side y <;> cases hsz : side (hm0 y) <;> simp_all
      · refine ⟨?_, by rcases y with ⟨⟨j, r⟩, b⟩; cases b <;> rfl⟩
        have := h1 y; cases hsy : side y <;> cases hsz : side (hm1 ht_pos y) <;> simp_all
      · refine ⟨?_, rfl⟩
        have := h2 y.1 s' y.2 hm hf; cases hsy : side y <;> cases hsz : side (s', !y.2) <;> simp_all
    rw [hflip.1, hflip.2, ih]
    cases side x <;> cases x.2 <;> cases y.2 <;> rfl

lemma not_orientable_of_flip_false {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (mate : Side t → Option (Side t)) (flip : Side t → Bool)
    (hconn : ∀ x y : HFlag t, Relation.ReflTransGen (FlipTrueStep ht_pos mate flip) x y)
    {s₁ s₂ : Side t} (hm : mate s₁ = some s₂) (hf : flip s₁ = false)
    (side : HFlag t → Bool)
    (h0 : ∀ x, side (hm0 x) ≠ side x)
    (h1 : ∀ x, side (hm1 ht_pos x) ≠ side x)
    (h2 : ∀ s s' b, mate s = some s' → side (s', xor b (flip s)) ≠ side (s, b)) :
    False := by
  have h2t : ∀ s s' b, mate s = some s' → flip s = true → side (s', !b) ≠ side (s, b) := by
    intro s s' b hms hft; have := h2 s s' b hms; rwa [hft, Bool.xor_true] at this
  have heq := flipTrueStep_parity ht_pos mate flip side h0 h1 h2t (hconn (s₁, false) (s₂, false))
  simp only [Bool.xor_self, Bool.xor_false] at heq
  have hne := h2 s₁ s₂ false hm
  rw [hf, Bool.xor_false] at hne
  exact hne heq

/-- `ATTACH_MONOGON j` soundness (`t j = 1`, `L ≥ 2`). -/
lemma attachMonogon_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (j : Fin m) (hj : t j = 1)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hunused : j ∉ S.usedFaces) (hL : 2 ≤ S.boundary.length) :
    (attachMonogon j hj S).Valid ht_pos := by
  let s0 : Side t := ⟨j, ⟨0, by omega⟩⟩
  have hs0_start : edgeStart ht_pos (s0, true) = s0 := by
    change (⟨j, finPrev (ht_pos j) ⟨0, by omega⟩⟩ : Side t) = s0
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [finPrev, s0, hj])))
  have hs0_end : edgeEnd ht_pos (s0, true) = s0 := rfl
  have hs0_not_used : s0.1 ∉ S.usedFaces := hunused
  have hs0_unmated : S.mate s0 = none := by
    cases hm : S.mate s0 with
    | none => rfl
    | some s' => exact absurd ((hS.used_partition s0).mpr (Or.inl (by simp [hm]))) hs0_not_used
  have hj_not_in_C : ∀ C ∈ S.closedVerts ++ S.openVerts, ∀ r : Fin (t j), ⟨j, r⟩ ∉ C := by
    intro C hC r hr; exact hunused ((hS.verts_cover ⟨j, r⟩).mpr ⟨C, hC, hr⟩)
  have hface_eq : ∀ s : Side t, s.1 = j → s = s0 := by
    rintro ⟨j', r⟩ h; dsimp at h; subst h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [s0]; omega)))
  rcases hb : S.boundary with _ | ⟨b0, brest⟩
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, vrest⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have h0 : [] = brest := by have := hS.len_eq; rw [hb, hv] at this; simpa using this
      rw [hb, ← h0] at hL; simp at hL
    · have hlen : vrest.length + 1 = brest.length := by
        have := hS.len_eq; rw [hb, hv] at this; simp only [List.length_cons] at this; omega
      have hb0_mem : b0.1 ∈ S.boundary.map Prod.fst := by rw [hb]; simp
      have hb0_used : b0.1.1 ∈ S.usedFaces := (hS.used_partition b0.1).mpr (Or.inr hb0_mem)
      have hb0_ne_s0 : b0.1 ≠ s0 := by intro h; rw [h] at hb0_used; exact hunused hb0_used
      have hu0 : S.mate b0.1 = none := hS.boundary_unmated b0.1 hb0_mem
      have hmate_s := glueMate_symm_of_unused hu0 hs0_unmated hS.mate_symm
      have hflip_s := glueFlipFn_symm hu0 hs0_unmated hS.mate_symm hS.flip_symm
        (f := glueFlip b0 (s0, true) false)
      have hbc := hS.boundary_corners
      have hb0c : edgeStart ht_pos b0 ∈ v0 ∧ edgeEnd ht_pos b0 ∈ v1 := by
        have h0 := hbc ⟨0, by rw [hb]; simp⟩
        have hm1 : 1 % (brest.length + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hb, hv, hm1] using h0
      have h_eq_state : attachMonogon j hj S =
          { usedFaces   := insert j S.usedFaces
            mate        := glueMate S.mate b0.1 s0
            flip        := glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)
            boundary    := brest
            openVerts   := (v0 ∪ v1 ∪ {s0}) :: vrest
            closedVerts := S.closedVerts } := by
        dsimp only [attachMonogon]; rw [hb, hv]
      let L' := S.closedVerts ++ (v0 ∪ v1 ∪ {s0}) :: vrest
      have hperm0 : (S.closedVerts ++ S.openVerts).Perm (v0 :: v1 :: (S.closedVerts ++ vrest)) := by
        rw [hv]
        refine List.perm_append_comm.trans ?_
        simp only [List.cons_append]
        exact List.Perm.cons v0 (List.Perm.cons v1 List.perm_append_comm)
      have hdisj_old : (v0 :: v1 :: (S.closedVerts ++ vrest)).Pairwise Disjoint :=
        hS.verts_disjoint.perm hperm0 (fun h => h.symm)
      have hdisj_v0v1 : ((v0 ∪ v1) :: (S.closedVerts ++ vrest)).Pairwise Disjoint :=
        pairwise_disjoint_merge_head hdisj_old
      have hdisj_L' : L'.Pairwise Disjoint := by
        have hD : ((v0 ∪ v1 ∪ {s0}) :: (S.closedVerts ++ vrest)).Pairwise Disjoint := by
          rw [List.pairwise_cons] at hdisj_v0v1 ⊢
          refine ⟨fun X hX => ?_, hdisj_v0v1.2⟩
          have hXold : X ∈ S.closedVerts ++ S.openVerts := by
            rcases List.mem_append.mp hX with hc | hvr
            · exact List.mem_append_left _ hc
            · exact List.mem_append_right _ (by rw [hv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvr))
          exact Finset.disjoint_union_left.mpr
            ⟨hdisj_v0v1.1 X hX, Finset.disjoint_singleton_left.mpr (hj_not_in_C X hXold _)⟩
        exact hD.perm List.perm_middle.symm (fun h => h.symm)
      have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' := by
        intro C hC
        have hC' := hperm0.subset hC
        simp only [List.mem_cons, List.mem_append] at hC'
        rcases hC' with h0 | h1 | hc | hvr
        · rw [h0]; exact ⟨v0 ∪ v1 ∪ {s0}, by simp [L'],
            Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left⟩
        · rw [h1]; exact ⟨v0 ∪ v1 ∪ {s0}, by simp [L'],
            Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left⟩
        · exact ⟨C, by simp [L', hc], Finset.Subset.rfl⟩
        · exact ⟨C, by simp [L', hvr], Finset.Subset.rfl⟩
      have huniq : ∀ x C', C' ∈ L' → x ∈ v0 ∪ v1 ∪ {s0} → x ∈ C' → C' = v0 ∪ v1 ∪ {s0} :=
        fun _ C' hC' hx hx' =>
          pairwise_disjoint_mem_eq hdisj_L' hC' (by simp [L']) hx' hx
      rw [h_eq_state]
      refine {
        len_eq := by simp; omega
        mate_symm := hmate_s
        mate_irrefl := glueMate_irrefl hb0_ne_s0 hS.mate_irrefl
        flip_symm := hflip_s
        used_partition := fun s => by
          rw [Finset.mem_insert]
          by_cases hs0' : s = s0
          · subst hs0'; simp [glueMate, hb0_ne_s0.symm, s0]
          · by_cases hb0' : s = b0.1
            · subst hb0'; simp [glueMate, hb0_used]
            · simp only [glueMate, hb0', hs0', ↓reduceIte]
              have hsj : s.1 ≠ j := fun h => hs0' (hface_eq s h)
              rw [hS.used_partition s, hb]
              simp [hb0', hsj]
        boundary_nodup := by
          have hnd := hS.boundary_nodup; rw [hb, List.map_cons, List.nodup_cons] at hnd
          exact hnd.2
        boundary_unmated := fun s hs => by
          have hnd := hS.boundary_nodup; rw [hb, List.map_cons, List.nodup_cons] at hnd
          have h1 : s ≠ b0.1 := fun h => hnd.1 (h ▸ hs)
          have hs_in : s ∈ S.boundary.map Prod.fst := by rw [hb, List.map_cons]; exact List.mem_cons_of_mem _ hs
          have hs_used : s.1 ∈ S.usedFaces := (hS.used_partition s).mpr (Or.inr hs_in)
          have h2 : s ≠ s0 := fun h => hunused (by rw [h] at hs_used; exact hs_used)
          simp [glueMate, h1, h2, hS.boundary_unmated s hs_in]
        verts_nonempty := fun C' hC' => by
          change C' ∈ L' at hC'; simp only [L', List.mem_append, List.mem_cons] at hC'
          rcases hC' with hc | rfl | hr
          · exact hS.verts_nonempty C' (by simp [hc])
          · exact ⟨s0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
          · exact hS.verts_nonempty C' (by rw [hv]; simp [hr])
        verts_disjoint := hdisj_L'
        verts_cover := fun c => by
          rw [Finset.mem_insert]
          constructor
          · rintro (hcj | hco)
            · have := hface_eq c hcj; subst this
              exact ⟨v0 ∪ v1 ∪ {s0}, by simp [L'], Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
            · rcases (hS.verts_cover c).mp hco with ⟨C, hC, hcC⟩
              rcases hsub C hC with ⟨C', hC', hCC'⟩
              exact ⟨C', hC', hCC' hcC⟩
          · rintro ⟨C', hC', hc'⟩
            change C' ∈ L' at hC'; simp only [L', List.mem_append, List.mem_cons] at hC'
            rcases hC' with hc | rfl | hr
            · exact Or.inr ((hS.verts_cover c).mpr ⟨C', by simp [hc], hc'⟩)
            · simp only [Finset.mem_union, Finset.mem_singleton] at hc'
              rcases hc' with (hv0 | hv1) | rfl
              · exact Or.inr ((hS.verts_cover c).mpr ⟨v0, by rw [hv]; simp, hv0⟩)
              · exact Or.inr ((hS.verts_cover c).mpr ⟨v1, by rw [hv]; simp, hv1⟩)
              · exact Or.inl rfl
            · exact Or.inr ((hS.verts_cover c).mpr ⟨C', by rw [hv]; simp [hr], hc'⟩)
        boundary_corners := fun k => by
          rcases k with ⟨kv, hk⟩
          have horig := hbc ⟨kv + 1, by rw [hb]; simp; exact hk⟩
          simp only [hb, hv, List.getElem_cons_succ, List.length_cons] at horig
          have hbl : kv < brest.length := hk
          constructor
          · cases kv with
            | zero =>
              have h1' : edgeStart ht_pos (GetElem.getElem brest 0 hbl) ∈ v1 := by simpa using horig.1
              simp only [List.getElem_cons_zero]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ h1')
            | succ k' =>
              simpa using horig.1
          · by_cases hlast : kv + 1 < brest.length
            · have hm : (kv + 1) % brest.length = kv + 1 := Nat.mod_eq_of_lt hlast
              have hm2 : (kv + 1 + 1) % (brest.length + 1) = kv + 2 := Nat.mod_eq_of_lt (by omega)
              simp only [hm, List.getElem_cons_succ]
              simpa [hm2] using horig.2
            · have hm : (kv + 1) % brest.length = 0 := by
                have : kv + 1 = brest.length := by omega
                rw [this, Nat.mod_self]
              have hm2 : (kv + 1 + 1) % (brest.length + 1) = 0 := by
                have : kv + 1 + 1 = brest.length + 1 := by omega
                rw [this, Nat.mod_self]
              have hend : edgeEnd ht_pos (GetElem.getElem brest kv hbl) ∈ v0 := by simpa [hm2] using horig.2
              simp only [hm, List.getElem_cons_zero]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ hend)
        m2_respects := m2_respects_glue ht_pos S hS b0 (s0, true) false hu0 hs0_unmated L' hdisj_L' hsub
          (fun C' hC' => by
            simp only [Bool.false_eq_true, ↓reduceIte, hs0_end]
            exact ⟨fun h => by
                rw [huniq _ C' hC' (Finset.mem_union_left _ (Finset.mem_union_left _ hb0c.1)) h]
                exact Finset.mem_union_right _ (Finset.mem_singleton_self _),
              fun h => by
                rw [huniq _ C' hC' (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h]
                exact Finset.mem_union_left _ (Finset.mem_union_left _ hb0c.1)⟩)
          (fun C' hC' => by
            simp only [Bool.false_eq_true, ↓reduceIte, hs0_start]
            exact ⟨fun h => by
                rw [huniq _ C' hC' (Finset.mem_union_left _ (Finset.mem_union_right _ hb0c.2)) h]
                exact Finset.mem_union_right _ (Finset.mem_singleton_self _),
              fun h => by
                rw [huniq _ C' hC' (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h]
                exact Finset.mem_union_left _ (Finset.mem_union_right _ hb0c.2)⟩)
        verts_orbit := by
          intro C' hC' c₁ h1 c₂ h2
          change C' ∈ L' at hC'; simp only [L', List.mem_append, List.mem_cons] at hC'
          rcases hC' with hc | rfl | hr
          · exact sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
              (hS.verts_orbit C' (by simp [hc]) c₁ h1 c₂ h2)
          · have hA : ∀ x ∈ v0, ∀ y ∈ v0, SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                (hS.verts_orbit v0 (by rw [hv]; simp) x hx y hy)
            have hB : ∀ x ∈ v1, ∀ y ∈ v1, SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                (hS.verts_orbit v1 (by rw [hv]; simp) x hx y hy)
            have hlink1 : SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) (edgeStart ht_pos b0) s0 := by
              have := cornerStep_glue_start ht_pos S.mate S.flip b0 (s0, true) false
              simp only [Bool.false_eq_true, ↓reduceIte, hs0_end] at this
              exact Relation.ReflTransGen.single this
            have hlink2 : SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) (edgeEnd ht_pos b0) s0 := by
              have := cornerStep_glue_end ht_pos S.mate S.flip b0 (s0, true) false
              simp only [Bool.false_eq_true, ↓reduceIte, hs0_start] at this
              exact Relation.ReflTransGen.single this
            have hto_s0 : ∀ x ∈ v0 ∪ v1 ∪ {s0},
                SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                  (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x s0 := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton] at hx
              rcases hx with (hv0 | hv1) | rfl
              · exact Relation.ReflTransGen.trans (hA x hv0 _ hb0c.1) hlink1
              · exact Relation.ReflTransGen.trans (hB x hv1 _ hb0c.2) hlink2
              · exact Relation.ReflTransGen.refl
            exact Relation.ReflTransGen.trans (hto_s0 c₁ h1)
              (sameCornerOrbit_symm ht_pos hmate_s hflip_s (hto_s0 c₂ h2))
          · exact sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
              (hS.verts_orbit C' (by rw [hv]; simp [hr]) c₁ h1 c₂ h2)
        used_connected := by
          have hlink := sameCornerOrbit_to_all ht_pos
            (Relation.ReflTransGen.single (cornerStep_glue_end ht_pos S.mate S.flip b0 (s0, true) false))
          simp only [Bool.false_eq_true, ↓reduceIte, hs0_start] at hlink
          have hlink_rev := sameAllOrbit_symm ht_pos hmate_s hflip_s hlink
          have hend_used : (edgeEnd ht_pos b0).1 ∈ S.usedFaces := by
            have : (edgeEnd ht_pos b0).1 = b0.1.1 := by rcases b0 with ⟨_, o⟩; cases o <;> simp [edgeEnd, endFlag, corner]
            rw [this]; exact hb0_used
          intro c₁ c₂ h1 h2
          simp only [Finset.mem_insert] at h1 h2
          rcases h1 with h1j | h1o <;> rcases h2 with h2j | h2o
          · rw [hface_eq c₁ h1j, hface_eq c₂ h2j]; exact Relation.ReflTransGen.refl
          · rw [hface_eq c₁ h1j]
            exact Relation.ReflTransGen.trans hlink_rev
              (sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected _ _ hend_used h2o))
          · rw [hface_eq c₂ h2j]
            exact Relation.ReflTransGen.trans
              (sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected _ _ h1o hend_used)) hlink
          · exact sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected c₁ c₂ h1o h2o)
      }

/-! ### 6e. Clean card-evolution lemmas + `realizes_n1` + `realizes_m1` + `Theorem 3A` -/

lemma initState_spec {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j) (j : Fin m) :
    (initState ht_pos j).usedFaces = {j} ∧
    (initState ht_pos j).boundary.length = t j ∧
    (initState ht_pos j).openVerts.map Finset.card = List.replicate (t j) 1 ∧
    (initState ht_pos j).closedVerts = [] := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp [initState]
  · apply List.ext_getElem <;> simp [initState]

lemma attachFace_spec {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (j : Fin m) (hj : 2 ≤ t j) (S : OnlineState t) (hS : S.Valid ht_pos)
    (hunused : j ∉ S.usedFaces) (hL : 2 ≤ S.boundary.length) :
    (attachFace j hj S).usedFaces = insert j S.usedFaces ∧
    (attachFace j hj S).boundary.length = S.boundary.length + t j - 2 ∧
    (attachFace j hj S).closedVerts = S.closedVerts ∧
    ∀ v0 v1 vrest, S.openVerts = v0 :: v1 :: vrest →
      (attachFace j hj S).openVerts.map Finset.card =
        (v0.card + 1) :: (List.replicate (t j - 2) 1 ++ (v1.card + 1) :: vrest.map Finset.card) := by
  have hj_not : ∀ C ∈ S.closedVerts ++ S.openVerts, ∀ r : Fin (t j), ⟨j, r⟩ ∉ C :=
    fun C hC r hr => hunused ((hS.verts_cover ⟨j, r⟩).mpr ⟨C, hC, hr⟩)
  rcases hb : S.boundary with _ | ⟨b0, _ | ⟨b1, brest'⟩⟩
  · rw [hb] at hL; simp at hL
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, vrest⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have hs0 : (⟨j, ⟨0, by omega⟩⟩ : Side t) ∉ v0 := hj_not v0 (by rw [hv]; simp) _
      have hsl : (⟨j, ⟨t j - 1, by omega⟩⟩ : Side t) ∉ v1 := hj_not v1 (by rw [hv]; simp) _
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [attachFace]; rw [hb, hv]
      · dsimp only [attachFace]; rw [hb, hv]; simp; omega
      · dsimp only [attachFace]; rw [hb, hv]
      · intro v0' v1' vrest' heq
        simp only [List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
        dsimp only [attachFace]; rw [hb, hv]
        simp only [List.map_cons, List.map_append, List.map_ofFn, Finset.card_union_of_disjoint
          (Finset.disjoint_singleton_right.mpr hs0),
          Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hsl),
          Finset.card_singleton]
        congr 2
        apply List.ext_getElem <;> simp

lemma attachMonogon_spec {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (j : Fin m) (hj : t j = 1) (S : OnlineState t) (hS : S.Valid ht_pos)
    (hunused : j ∉ S.usedFaces) (hL : 2 ≤ S.boundary.length) :
    (attachMonogon j hj S).usedFaces = insert j S.usedFaces ∧
    (attachMonogon j hj S).boundary.length = S.boundary.length - 1 ∧
    (attachMonogon j hj S).closedVerts = S.closedVerts := by
  rcases hb : S.boundary with _ | ⟨b0, brest⟩
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, vrest⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have h0 : [] = brest := by have := hS.len_eq; rw [hb, hv] at this; simpa using this
      rw [hb, ← h0] at hL; simp at hL
    · refine ⟨?_, ?_, ?_⟩
      · dsimp only [attachMonogon]; rw [hb, hv]
      · dsimp only [attachMonogon]; rw [hb, hv]; simp
      · dsimp only [attachMonogon]; rw [hb, hv]

lemma foldZero_spec {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) (hL : 3 ≤ S.boundary.length) :
    (foldZero S).usedFaces = S.usedFaces ∧
    (foldZero S).boundary.length = S.boundary.length - 2 ∧
    ∀ v0 v1 v2 vrest, S.openVerts = v0 :: v1 :: v2 :: vrest →
      (foldZero S).openVerts.map Finset.card = (v0.card + v2.card) :: vrest.map Finset.card ∧
      (foldZero S).closedVerts.map Finset.card = v1.card :: S.closedVerts.map Finset.card := by
  rcases hb : S.boundary with _ | ⟨b0, _ | ⟨b1, brest⟩⟩
  · rw [hb] at hL; simp at hL
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vrest⟩⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have h0 : [] = brest := by have := hS.len_eq; rw [hb, hv] at this; simpa using this
      rw [hb, ← h0] at hL; simp at hL
    · have hdisj : Disjoint v0 v2 := by
        have hd := hS.verts_disjoint; rw [hv] at hd
        have hd' : (v0 :: v1 :: v2 :: (S.closedVerts ++ vrest)).Pairwise Disjoint :=
          hd.perm (by
            refine List.perm_append_comm.trans ?_
            simp only [List.cons_append]
            exact List.Perm.cons v0 (List.Perm.cons v1 (List.Perm.cons v2 List.perm_append_comm)))
            (fun h => h.symm)
        exact (List.pairwise_cons.mp hd').1 v2 (by simp)
      refine ⟨by dsimp only [foldZero]; rw [hb, hv],
              by dsimp only [foldZero]; rw [hb, hv]; simp, ?_⟩
      intro v0' v1' v2' vrest' heq
      simp only [List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [foldZero]; rw [hb, hv]
      simp [Finset.card_union_of_disjoint hdisj]

lemma crossAdjZero_spec {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) (hL : 3 ≤ S.boundary.length) :
    (crossAdjZero S).usedFaces = S.usedFaces ∧
    (crossAdjZero S).boundary.length = S.boundary.length - 2 ∧
    (crossAdjZero S).closedVerts = S.closedVerts ∧
    ∀ v0 v1 v2 vrest, S.openVerts = v0 :: v1 :: v2 :: vrest →
      (crossAdjZero S).openVerts.map Finset.card =
        (v0.card + v1.card + v2.card) :: vrest.map Finset.card := by
  rcases hb : S.boundary with _ | ⟨b0, _ | ⟨b1, brest⟩⟩
  · rw [hb] at hL; simp at hL
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vrest⟩⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have h0 : [] = brest := by have := hS.len_eq; rw [hb, hv] at this; simpa using this
      rw [hb, ← h0] at hL; simp at hL
    · have hd' : (v0 :: v1 :: v2 :: (S.closedVerts ++ vrest)).Pairwise Disjoint := by
        have hd := hS.verts_disjoint; rw [hv] at hd
        have hp : (S.closedVerts ++ v0 :: v1 :: v2 :: vrest).Perm
            (v0 :: v1 :: v2 :: (S.closedVerts ++ vrest)) := by
          refine List.perm_append_comm.trans ?_
          simp only [List.cons_append]
          exact List.Perm.cons v0 (List.Perm.cons v1 (List.Perm.cons v2 List.perm_append_comm))
        exact hd.perm hp (fun h => h.symm)
      have h01 : Disjoint v0 v1 := (List.pairwise_cons.mp hd').1 v1 (by simp)
      have h02 : Disjoint v0 v2 := (List.pairwise_cons.mp hd').1 v2 (by simp)
      have h12 : Disjoint v1 v2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hd').2).1 v2 (by simp)
      refine ⟨by dsimp only [crossAdjZero]; rw [hb, hv],
              by dsimp only [crossAdjZero]; rw [hb, hv]; simp,
              by dsimp only [crossAdjZero]; rw [hb, hv], ?_⟩
      intro v0' v1' v2' vrest' heq
      simp only [List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [crossAdjZero]; rw [hb, hv]
      simp only [List.map_cons, Finset.union_assoc, List.cons.injEq, and_true]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h01, h02⟩),
          Finset.card_union_of_disjoint h12]; omega

lemma closeTwisted_spec {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) (hL : S.boundary.length = 2) :
    (closeTwisted S).usedFaces = S.usedFaces ∧
    (closeTwisted S).boundary = [] ∧
    (closeTwisted S).openVerts = [] ∧
    (closeTwisted S).closedVerts.length = S.closedVerts.length + 1 := by
  rcases hb : S.boundary with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
  · rw [hb] at hL; simp at hL
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · dsimp only [closeTwisted]; rw [hb, hv]; simp
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
  · rw [hb] at hL; simp at hL

lemma attach_all_ge2 {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (fs : List (Fin m)) (hnd : fs.Nodup) (hge2 : ∀ j ∈ fs, 2 ≤ t j)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hdisj : ∀ j ∈ fs, j ∉ S.usedFaces) (hL : 2 ≤ S.boundary.length)
    (hclosed : S.closedVerts = []) :
    ∃ S' : OnlineState t, S'.Valid ht_pos ∧
      S'.usedFaces = S.usedFaces ∪ fs.toFinset ∧
      S'.boundary.length + 2 * fs.length = S.boundary.length + (fs.map t).sum ∧
      S'.closedVerts = [] := by
  induction fs generalizing S with
  | nil => exact ⟨S, hS, by simp, by simp, hclosed⟩
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    have hj2 : 2 ≤ t j := hge2 j (by simp)
    have hju : j ∉ S.usedFaces := hdisj j (by simp)
    let S₁ := attachFace j hj2 S
    have hS₁ : S₁.Valid ht_pos := attachFace_valid ht_pos j hj2 S hS hju (by omega)
    have hsp := attachFace_spec ht_pos j hj2 S hS hju hL
    have hdisj' : ∀ j' ∈ rest, j' ∉ S₁.usedFaces := by
      intro j' hj'
      rw [hsp.1, Finset.mem_insert]; push_neg
      exact ⟨fun h => hnd.1 (h ▸ hj'), hdisj j' (by simp [hj'])⟩
    rcases ih hnd.2 (fun j' hj' => hge2 j' (by simp [hj'])) S₁ hS₁ hdisj' (by rw [hsp.2.1]; omega)
      (by rw [hsp.2.2.1, hclosed]) with ⟨S', hS', hu', hl', hc'⟩
    refine ⟨S', hS', ?_, ?_, hc'⟩
    · rw [hu', hsp.1]; ext x; simp [or_left_comm, or_comm, or_assoc]
    · simp only [List.length_cons, List.map_cons, List.sum_cons]; rw [hsp.2.1] at hl'; omega

lemma attach_all_eq1 {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (fs : List (Fin m)) (hnd : fs.Nodup) (heq1 : ∀ j ∈ fs, t j = 1)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hdisj : ∀ j ∈ fs, j ∉ S.usedFaces) (hL : 2 + fs.length ≤ S.boundary.length)
    (hclosed : S.closedVerts = []) :
    ∃ S' : OnlineState t, S'.Valid ht_pos ∧
      S'.usedFaces = S.usedFaces ∪ fs.toFinset ∧
      S'.boundary.length + fs.length = S.boundary.length ∧
      S'.closedVerts = [] := by
  induction fs generalizing S with
  | nil => exact ⟨S, hS, by simp, by simp, hclosed⟩
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    have hj1 : t j = 1 := heq1 j (by simp)
    have hju : j ∉ S.usedFaces := hdisj j (by simp)
    let S₁ := attachMonogon j hj1 S
    have hS₁ : S₁.Valid ht_pos := attachMonogon_valid ht_pos j hj1 S hS hju (by simp at hL; omega)
    have hsp := attachMonogon_spec ht_pos j hj1 S hS hju (by simp at hL; omega)
    have hdisj' : ∀ j' ∈ rest, j' ∉ S₁.usedFaces := by
      intro j' hj'
      rw [hsp.1, Finset.mem_insert]; push_neg
      exact ⟨fun h => hnd.1 (h ▸ hj'), hdisj j' (by simp [hj'])⟩
    rcases ih hnd.2 (fun j' hj' => heq1 j' (by simp [hj'])) S₁ hS₁ hdisj'
      (by rw [hsp.2.1]; simp at hL; omega) (by rw [hsp.2.2, hclosed]) with ⟨S', hS', hu', hl', hc'⟩
    refine ⟨S', hS', ?_, ?_, hc'⟩
    · rw [hu', hsp.1]; ext x; simp [or_left_comm, or_comm, or_assoc]
    · simp only [List.length_cons]; rw [hsp.2.1] at hl'; omega

lemma cross_to_two {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (k : ℕ) (S : OnlineState t) (hS : S.Valid ht_pos)
    (hL : S.boundary.length = 2 + 2 * k) :
    ∃ S' : OnlineState t, S'.Valid ht_pos ∧
      S'.usedFaces = S.usedFaces ∧
      S'.boundary.length = 2 ∧
      S'.closedVerts = S.closedVerts := by
  induction k generalizing S with
  | zero => exact ⟨S, hS, rfl, by simpa using hL, rfl⟩
  | succ k' ih =>
    let S₁ := crossAdjZero S
    have hS₁ : S₁.Valid ht_pos := crossAdjZero_valid ht_pos S hS (by omega)
    have hsp := crossAdjZero_spec ht_pos S hS (by omega)
    rcases ih S₁ hS₁ (by rw [hsp.2.1]; omega) with ⟨S', hS', hu', hl', hc'⟩
    exact ⟨S', hS', hu'.trans hsp.1, hl', hc'.trans hsp.2.2.1⟩

/-- Unconditional `n = 1` realizability for ALL `m ≥ 1`, `∀ j, 0 < t j`, `∑ t = 2e`, `1 + m ≤ e`. -/
theorem realizes_n1 {e m : ℕ} (hm : 0 < m)
    (d : Fin 1 → ℕ) (t : Fin m → ℕ)
    (ht_pos : ∀ j, 0 < t j)
    (hd_sum : (∑ i, d i) = 2 * e) (ht_sum : (∑ j, t j) = 2 * e)
    (he : 1 + m ≤ e) :
    ∃ M : FlagMap e, HasDegrees M d t := by
  have hd0 : d 0 = 2 * e := by simpa using hd_sum
  have hex_ge2 : ∃ j0 : Fin m, 2 ≤ t j0 := by
    by_contra hall; push_neg at hall
    have hle : ∑ j : Fin m, t j ≤ ∑ _j : Fin m, 1 :=
      Finset.sum_le_sum (fun j _ => by have := hall j; omega)
    simp at hle; omega
  rcases hex_ge2 with ⟨j0, hj0⟩
  let rest : List (Fin m) := (Finset.univ.erase j0).toList
  let fs2 : List (Fin m) := rest.filter (fun j => decide (2 ≤ t j))
  let fs1 : List (Fin m) := rest.filter (fun j => decide (t j = 1))
  have hrest_nd : rest.Nodup := Finset.nodup_toList _
  have hfs2_nd : fs2.Nodup := hrest_nd.filter _
  have hfs1_nd : fs1.Nodup := hrest_nd.filter _
  have hfs2_ge2 : ∀ j ∈ fs2, 2 ≤ t j := fun j hj => by simpa [fs2] using (List.mem_filter.mp hj).2
  have hfs1_eq1 : ∀ j ∈ fs1, t j = 1 := fun j hj => by simpa [fs1] using (List.mem_filter.mp hj).2
  have hj0_not_fs2 : ∀ j ∈ fs2, j ∉ ({j0} : Finset (Fin m)) := by
    intro j hj
    have hmem := (List.mem_filter.mp hj).1
    simp [rest] at hmem; simp [hmem]
  have hpart : ∀ j ∈ rest, (j ∈ fs2 ∨ j ∈ fs1) ∧ ¬(j ∈ fs2 ∧ j ∈ fs1) := by
    intro j hj
    have hp := ht_pos j
    constructor
    · by_cases h2 : 2 ≤ t j
      · left; exact List.mem_filter.mpr ⟨hj, by simp [h2]⟩
      · right; exact List.mem_filter.mpr ⟨hj, by simp; omega⟩
    · rintro ⟨h2, h1⟩
      have := hfs2_ge2 j h2; have := hfs1_eq1 j h1; omega
  have hlen_sum : 1 + fs2.length + fs1.length = m := by
    have hdisj : Disjoint fs2.toFinset fs1.toFinset := by
      rw [Finset.disjoint_left]; intro j h2 h1
      rw [List.mem_toFinset] at h2 h1
      exact (hpart j (List.mem_filter.mp h2).1).2 ⟨h2, h1⟩
    have hunion : fs2.toFinset ∪ fs1.toFinset = Finset.univ.erase j0 := by
      ext j; simp only [Finset.mem_union, List.mem_toFinset]
      constructor
      · rintro (h2 | h1)
        · exact (Finset.mem_toList.mp (List.mem_filter.mp h2).1)
        · exact (Finset.mem_toList.mp (List.mem_filter.mp h1).1)
      · intro hj; exact (hpart j (Finset.mem_toList.mpr hj)).1
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hfs2_nd,
        List.toFinset_card_of_nodup hfs1_nd, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hsum_split : t j0 + (fs2.map t).sum + fs1.length = 2 * e := by
    have hfs1_sum : (fs1.map t).sum = fs1.length := by
      have : fs1.map t = List.replicate fs1.length 1 := by
        apply List.ext_getElem <;> simp
        intro i hi; exact hfs1_eq1 _ (List.getElem_mem hi)
      rw [this]; simp
    have hdisj : Disjoint fs2.toFinset fs1.toFinset := by
      rw [Finset.disjoint_left]; intro j h2 h1
      rw [List.mem_toFinset] at h2 h1
      exact (hpart j (List.mem_filter.mp h2).1).2 ⟨h2, h1⟩
    have hunion : fs2.toFinset ∪ fs1.toFinset = Finset.univ.erase j0 := by
      ext j; simp only [Finset.mem_union, List.mem_toFinset]
      constructor
      · rintro (h2 | h1)
        · exact Finset.mem_toList.mp (List.mem_filter.mp h2).1
        · exact Finset.mem_toList.mp (List.mem_filter.mp h1).1
      · intro hj; exact (hpart j (Finset.mem_toList.mpr hj)).1
    have htot := Finset.add_sum_erase Finset.univ t (Finset.mem_univ j0)
    rw [← hunion, Finset.sum_union hdisj,
        List.sum_toFinset t hfs2_nd,
        List.sum_toFinset t hfs1_nd, hfs1_sum, ht_sum] at htot
    simpa [add_assoc] using htot
  let S₀ := initState ht_pos j0
  have hS₀ : S₀.Valid ht_pos := initState_valid ht_pos j0
  have hsp0 := initState_spec ht_pos j0
  rcases attach_all_ge2 ht_pos fs2 hfs2_nd hfs2_ge2 S₀ hS₀
    (by rw [hsp0.1]; exact hj0_not_fs2) (by rw [hsp0.2.1]; exact hj0) hsp0.2.2.2
    with ⟨S₁, hS₁, hu₁, hl₁, hc₁⟩
  have hdisj1 : ∀ j ∈ fs1, j ∉ S₁.usedFaces := by
    intro j hj
    rw [hu₁, hsp0.1, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]; push_neg
    refine ⟨?_, fun h2 => (hpart j (List.mem_filter.mp hj).1).2 ⟨h2, hj⟩⟩
    have hmem := (List.mem_filter.mp hj).1; simp [rest] at hmem; exact hmem
  have hL₁_ge : 2 + fs1.length ≤ S₁.boundary.length := by
    rw [hsp0.2.1] at hl₁; omega
  rcases attach_all_eq1 ht_pos fs1 hfs1_nd hfs1_eq1 S₁ hS₁ hdisj1 hL₁_ge hc₁
    with ⟨S₂, hS₂, hu₂, hl₂, hc₂⟩
  have hu₂_univ : S₂.usedFaces = Finset.univ := by
    ext j; simp only [Finset.mem_univ, iff_true]
    rw [hu₂, hu₁, hsp0.1, Finset.mem_union, Finset.mem_union, Finset.mem_singleton,
        List.mem_toFinset, List.mem_toFinset]
    by_cases hjj : j = j0
    · left; left; exact hjj
    · have hjr : j ∈ rest := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j⟩)
      rcases (hpart j hjr).1 with h2 | h1
      · left; right; exact h2
      · right; exact h1
  have hL₂_eq : S₂.boundary.length = 2 + 2 * (e - m) := by
    rw [hsp0.2.1] at hl₁; omega
  rcases cross_to_two ht_pos (e - m) S₂ hS₂ hL₂_eq with ⟨S₃, hS₃, hu₃, hl₃, hc₃⟩
  let S₄ := closeTwisted S₃
  have hS₄ : S₄.Valid ht_pos := closeTwisted_valid ht_pos S₃ hS₃ hl₃
  have hsp₄ := closeTwisted_spec ht_pos S₃ hS₃ hl₃
  have hsum4 := OnlineState.sum_cards_eq ht_pos S₄ hS₄
  have hc4_len : S₄.closedVerts.length = 1 := by rw [hsp₄.2.2.2, hc₃, hc₂]; simp
  rcases hcv : S₄.closedVerts with _ | ⟨v, vs⟩
  · rw [hcv] at hc4_len; simp at hc4_len
  · have hvs : vs = [] := by rw [hcv] at hc4_len; simpa using hc4_len
    subst hvs
    have hv_card : v.card = 2 * e := by
      rw [hsp₄.1, hu₃, hu₂_univ, ht_sum, hsp₄.2.2.1, hcv] at hsum4
      simpa using hsum4
    have hperm : (S₄.closedVerts.map Finset.card).Perm (List.ofFn d) := by
      rw [hcv]; simp [hv_card, hd0]
    exact OnlineState.toFlagMap_perm ht_pos ht_sum S₄ hS₄ hsp₄.2.1 (hsp₄.1.trans (hu₃.trans hu₂_univ)) hperm

/-- Unconditional `m = 1` realizability (exact dual of `realizes_n1`). -/
theorem realizes_m1 {e n : ℕ} (hn : 0 < n)
    (d : Fin n → ℕ) (t : Fin 1 → ℕ)
    (hd_pos : ∀ i, 0 < d i)
    (hd_sum : (∑ i, d i) = 2 * e) (ht_sum : (∑ j, t j) = 2 * e)
    (he : n + 1 ≤ e) :
    ∃ M : FlagMap e, HasDegrees M d t :=
  exists_dual (realizes_n1 hn t d hd_pos ht_sum hd_sum (by omega))


/-! ### 7. `attachMonogonClose_valid`, `crossNonAdj_valid`, `rotateN_spec`, Theorems 2, 3A, 3B -/

/-- `ATTACH_MONOGON_CLOSE j` soundness (`t j = 1`, `L = 1`). -/
lemma attachMonogonClose_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (j : Fin m) (hj : t j = 1)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hunused : j ∉ S.usedFaces) (hL : S.boundary.length = 1) :
    (attachMonogonClose j hj S).Valid ht_pos := by
  let s0 : Side t := ⟨j, ⟨0, by omega⟩⟩
  have hs0_start : edgeStart ht_pos (s0, true) = s0 := by
    change (⟨j, finPrev (ht_pos j) ⟨0, by omega⟩⟩ : Side t) = s0
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [finPrev, s0, hj])))
  have hs0_end : edgeEnd ht_pos (s0, true) = s0 := rfl
  have hs0_unmated : S.mate s0 = none := by
    cases hm : S.mate s0 with
    | none => rfl
    | some _ => exact absurd ((hS.used_partition s0).mpr (Or.inl (by simp [hm]))) hunused
  have hj_not_in_C : ∀ C ∈ S.closedVerts ++ S.openVerts, ∀ r : Fin (t j), ⟨j, r⟩ ∉ C :=
    fun C hC r hr => hunused ((hS.verts_cover ⟨j, r⟩).mpr ⟨C, hC, hr⟩)
  have hface_eq : ∀ s : Side t, s.1 = j → s = s0 := by
    rintro ⟨j', r⟩ h; dsimp at h; subst h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [s0]; omega)))
  rcases hb : S.boundary with _ | ⟨b0, _ | _⟩
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | _⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · have hb0_mem : b0.1 ∈ S.boundary.map Prod.fst := by rw [hb]; simp
      have hb0_used : b0.1.1 ∈ S.usedFaces := (hS.used_partition b0.1).mpr (Or.inr hb0_mem)
      have hb0_ne_s0 : b0.1 ≠ s0 := fun h => hunused (by
        have h1 : b0.1.1 = j := congrArg Sigma.fst h
        exact h1 ▸ hb0_used)
      have hu0 : S.mate b0.1 = none := hS.boundary_unmated b0.1 hb0_mem
      have hmate_s := glueMate_symm_of_unused hu0 hs0_unmated hS.mate_symm
      have hflip_s := glueFlipFn_symm hu0 hs0_unmated hS.mate_symm hS.flip_symm
        (f := glueFlip b0 (s0, true) false)
      have hb0c : edgeStart ht_pos b0 ∈ v0 ∧ edgeEnd ht_pos b0 ∈ v0 := by
        have h0 := hS.boundary_corners ⟨0, by rw [hb]; simp⟩
        simpa [hb, hv] using h0
      have h_eq_state : attachMonogonClose j hj S =
          { usedFaces   := insert j S.usedFaces
            mate        := glueMate S.mate b0.1 s0
            flip        := glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)
            boundary    := []
            openVerts   := []
            closedVerts := (v0 ∪ {s0}) :: S.closedVerts } := by
        dsimp only [attachMonogonClose]; rw [hb, hv]
      let L' := (v0 ∪ {s0}) :: S.closedVerts
      have hperm0 : (S.closedVerts ++ S.openVerts).Perm (v0 :: S.closedVerts) := by
        rw [hv]; exact List.perm_append_comm
      have hdisj_old : (v0 :: S.closedVerts).Pairwise Disjoint :=
        hS.verts_disjoint.perm hperm0 (fun h => h.symm)
      have hdisj_L' : L'.Pairwise Disjoint := by
        rw [List.pairwise_cons] at hdisj_old ⊢
        refine ⟨fun X hX => Finset.disjoint_union_left.mpr
          ⟨hdisj_old.1 X hX, Finset.disjoint_singleton_left.mpr
            (hj_not_in_C X (List.mem_append_left _ hX) _)⟩, hdisj_old.2⟩
      have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' := by
        intro C hC
        have hC' := hperm0.subset hC
        simp only [List.mem_cons] at hC'
        rcases hC' with h0 | hc
        · rw [h0]; exact ⟨v0 ∪ {s0}, List.mem_cons_self, Finset.subset_union_left⟩
        · exact ⟨C, List.mem_cons_of_mem _ hc, Finset.Subset.rfl⟩
      have huniq : ∀ x C', C' ∈ L' → x ∈ v0 ∪ {s0} → x ∈ C' → C' = v0 ∪ {s0} :=
        fun _ C' hC' hx hx' => pairwise_disjoint_mem_eq hdisj_L' hC' (by simp [L']) hx' hx
      rw [h_eq_state]
      refine {
        len_eq := rfl
        mate_symm := hmate_s
        mate_irrefl := glueMate_irrefl hb0_ne_s0 hS.mate_irrefl
        flip_symm := hflip_s
        used_partition := fun s => by
          rw [Finset.mem_insert]
          by_cases hs0' : s = s0
          · subst hs0'; simp [glueMate, hb0_ne_s0.symm, s0]
          · by_cases hb0' : s = b0.1
            · subst hb0'; simp [glueMate, hb0_used]
            · simp only [glueMate, hb0', hs0', ↓reduceIte]
              have hsj : s.1 ≠ j := fun h => hs0' (hface_eq s h)
              rw [hS.used_partition s, hb]; simp [hb0', hsj]
        boundary_nodup := by simp
        boundary_unmated := by simp
        verts_nonempty := fun C' hC' => by
          have : C' ∈ L' := by simpa [L'] using hC'
          simp only [L', List.mem_cons] at this
          rcases this with rfl | hc
          · exact ⟨s0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
          · exact hS.verts_nonempty C' (by simp [hc])
        verts_disjoint := by simpa [L'] using hdisj_L'
        verts_cover := fun c => by
          rw [Finset.mem_insert]
          constructor
          · rintro (hcj | hco)
            · have := hface_eq c hcj; subst this
              exact ⟨v0 ∪ {s0}, by simp, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
            · rcases (hS.verts_cover c).mp hco with ⟨C, hC, hcC⟩
              rcases hsub C hC with ⟨C', hC', hCC'⟩
              exact ⟨C', by simpa [L'] using hC', hCC' hcC⟩
          · rintro ⟨C', hC', hc'⟩
            have : C' ∈ L' := by simpa [L'] using hC'
            simp only [L', List.mem_cons] at this
            rcases this with rfl | hc
            · simp only [Finset.mem_union, Finset.mem_singleton] at hc'
              rcases hc' with hv0 | rfl
              · exact Or.inr ((hS.verts_cover c).mpr ⟨v0, by rw [hv]; simp, hv0⟩)
              · exact Or.inl rfl
            · exact Or.inr ((hS.verts_cover c).mpr ⟨C', by simp [hc], hc'⟩)
        boundary_corners := fun k => by exfalso; exact Nat.not_lt_zero k.val k.isLt
        m2_respects := by
          simpa [L'] using m2_respects_glue ht_pos S hS b0 (s0, true) false hu0 hs0_unmated L' hdisj_L' hsub
            (fun C' hC' => by
              simp only [Bool.false_eq_true, ↓reduceIte, hs0_end]
              exact ⟨fun h => by
                  rw [huniq _ C' hC' (Finset.mem_union_left _ hb0c.1) h]
                  exact Finset.mem_union_right _ (Finset.mem_singleton_self _),
                fun h => by
                  rw [huniq _ C' hC' (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h]
                  exact Finset.mem_union_left _ hb0c.1⟩)
            (fun C' hC' => by
              simp only [Bool.false_eq_true, ↓reduceIte, hs0_start]
              exact ⟨fun h => by
                  rw [huniq _ C' hC' (Finset.mem_union_left _ hb0c.2) h]
                  exact Finset.mem_union_right _ (Finset.mem_singleton_self _),
                fun h => by
                  rw [huniq _ C' hC' (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h]
                  exact Finset.mem_union_left _ hb0c.2⟩)
        verts_orbit := by
          intro C' hC' c₁ h1 c₂ h2
          have : C' ∈ L' := by simpa [L'] using hC'
          simp only [L', List.mem_cons] at this
          rcases this with rfl | hc
          · have hA : ∀ x ∈ v0, ∀ y ∈ v0, SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x y :=
              fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
                (hS.verts_orbit v0 (by rw [hv]; simp) x hx y hy)
            have hlink1 : SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) (edgeStart ht_pos b0) s0 := by
              have := cornerStep_glue_start ht_pos S.mate S.flip b0 (s0, true) false
              simp only [Bool.false_eq_true, ↓reduceIte, hs0_end] at this
              exact Relation.ReflTransGen.single this
            have hto_s0 : ∀ x ∈ v0 ∪ {s0},
                SameCornerOrbit ht_pos (glueMate S.mate b0.1 s0)
                  (glueFlipFn S.flip b0.1 s0 (glueFlip b0 (s0, true) false)) x s0 := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton] at hx
              rcases hx with hv0 | rfl
              · exact Relation.ReflTransGen.trans (hA x hv0 _ hb0c.1) hlink1
              · exact Relation.ReflTransGen.refl
            exact Relation.ReflTransGen.trans (hto_s0 c₁ h1)
              (sameCornerOrbit_symm ht_pos hmate_s hflip_s (hto_s0 c₂ h2))
          · exact sameCornerOrbit_mono_glue ht_pos hu0 hs0_unmated
              (hS.verts_orbit C' (by simp [hc]) c₁ h1 c₂ h2)
        used_connected := by
          have hlink := sameCornerOrbit_to_all ht_pos
            (Relation.ReflTransGen.single (cornerStep_glue_end ht_pos S.mate S.flip b0 (s0, true) false))
          simp only [Bool.false_eq_true, ↓reduceIte, hs0_start] at hlink
          have hlink_rev := sameAllOrbit_symm ht_pos hmate_s hflip_s hlink
          have hend_used : (edgeEnd ht_pos b0).1 ∈ S.usedFaces := by
            have : (edgeEnd ht_pos b0).1 = b0.1.1 := by rcases b0 with ⟨_, o⟩; cases o <;> simp [edgeEnd, endFlag, corner]
            rw [this]; exact hb0_used
          intro c₁ c₂ h1 h2
          simp only [Finset.mem_insert] at h1 h2
          rcases h1 with h1j | h1o <;> rcases h2 with h2j | h2o
          · rw [hface_eq c₁ h1j, hface_eq c₂ h2j]; exact Relation.ReflTransGen.refl
          · rw [hface_eq c₁ h1j]
            exact Relation.ReflTransGen.trans hlink_rev
              (sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected _ _ hend_used h2o))
          · rw [hface_eq c₂ h2j]
            exact Relation.ReflTransGen.trans
              (sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected _ _ h1o hend_used)) hlink
          · exact sameAllOrbit_mono_glue ht_pos hu0 hs0_unmated (hS.used_connected c₁ c₂ h1o h2o)
      }
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
  · rw [hb] at hL; simp at hL

lemma attachMonogonClose_spec {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (j : Fin m) (hj : t j = 1) (S : OnlineState t) (hS : S.Valid ht_pos)
    (hL : S.boundary.length = 1) :
    (attachMonogonClose j hj S).usedFaces = insert j S.usedFaces ∧
    (attachMonogonClose j hj S).boundary = [] ∧
    (attachMonogonClose j hj S).openVerts = [] ∧
    (attachMonogonClose j hj S).closedVerts.length = S.closedVerts.length + 1 := by
  rcases hb : S.boundary with _ | ⟨b0, _ | _⟩
  · rw [hb] at hL; simp at hL
  · rcases hv : S.openVerts with _ | ⟨v0, _ | _⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · dsimp only [attachMonogonClose]; rw [hb, hv]; simp
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
  · rw [hb] at hL; simp at hL

/-- `CROSS_NONADJ p` soundness (`1 ≤ p`, `p + 2 < L`). -/
lemma crossNonAdj_valid {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (p : ℕ) (S : OnlineState t) (hS : S.Valid ht_pos)
    (hp1 : 1 ≤ p) (hp2 : p + 2 < S.boundary.length) :
    (crossNonAdj p S).Valid ht_pos := by
  have hcond : 1 ≤ p ∧ p + 2 < S.boundary.length ∧ S.openVerts.length = S.boundary.length :=
    ⟨hp1, hp2, hS.len_eq⟩
  let L := S.boundary.length
  let b0 := S.boundary[0]'(by omega)
  let arc1 := (S.boundary.drop 1).take p
  let bj := S.boundary[p + 1]'(by omega)
  let arc2 := S.boundary.drop (p + 2)
  let v0 := S.openVerts[0]'(by have := hS.len_eq; omega)
  let v1 := S.openVerts[1]'(by have := hS.len_eq; omega)
  let ov1 := (S.openVerts.drop 2).take (p - 1)
  let vj := S.openVerts[p + 1]'(by have := hS.len_eq; omega)
  let vj1 := S.openVerts[p + 2]'(by have := hS.len_eq; omega)
  let ov2 := S.openVerts.drop (p + 3)
  have h_arc1_len : arc1.length = p := by simp [arc1]; omega
  have h_arc2_len : arc2.length = L - p - 2 := by simp [arc2, L]; omega
  have h_ov1_len : ov1.length = p - 1 := by simp [ov1]; have := hS.len_eq; omega
  have h_ov2_len : ov2.length = L - p - 3 := by simp [ov2, L]; have := hS.len_eq; omega
  have hB_split : S.boundary = b0 :: (arc1 ++ bj :: arc2) := by
    apply List.ext_getElem
    · simp [h_arc1_len, h_arc2_len]; omega
    · intro i h1 h2
      cases i with
      | zero => simp [b0]
      | succ i' =>
        simp only [List.getElem_cons_succ]
        by_cases hi : i' < p
        · rw [List.getElem_append_left (by omega)]
          simp [arc1, List.getElem_take, List.getElem_drop, Nat.add_comm]
        · rw [List.getElem_append_right (by omega)]
          by_cases hEq : i' = p
          · subst hEq; simp [h_arc1_len, bj]
          · have hsub : i' - arc1.length = (i' - p - 1) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, arc2, List.getElem_drop]
            congr 1; omega
  have hV_split : S.openVerts = v0 :: v1 :: (ov1 ++ vj :: vj1 :: ov2) := by
    apply List.ext_getElem
    · simp [h_ov1_len, h_ov2_len]; have := hS.len_eq; omega
    · intro i h1 h2
      match i with
      | 0 => simp [v0]
      | 1 => simp [v1]
      | i' + 2 =>
        simp only [List.getElem_cons_succ]
        by_cases hi : i' < p - 1
        · rw [List.getElem_append_left (by omega)]
          simp [ov1, List.getElem_take, List.getElem_drop, Nat.add_comm]
        · rw [List.getElem_append_right (by omega)]
          by_cases hEq0 : i' = p - 1
          · subst hEq0
            have h0 : p - 1 - ov1.length = 0 := by omega
            simp only [h0, List.getElem_cons_zero, vj]; congr 1; omega
          · by_cases hEq1 : i' = p
            · have h1' : i' - ov1.length = 1 := by omega
              simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero, vj1]
              congr 1; omega
            · have hsub : i' - ov1.length = (i' - p - 1) + 2 := by omega
              simp only [hsub, List.getElem_cons_succ, ov2, List.getElem_drop]
              congr 1; omega
  have hb0_mem : b0.1 ∈ S.boundary.map Prod.fst := List.mem_map_of_mem (List.getElem_mem _)
  have hbj_mem : bj.1 ∈ S.boundary.map Prod.fst := List.mem_map_of_mem (List.getElem_mem _)
  have hu0 : S.mate b0.1 = none := hS.boundary_unmated b0.1 hb0_mem
  have huj : S.mate bj.1 = none := hS.boundary_unmated bj.1 hbj_mem
  have hb0_ne_bj : b0.1 ≠ bj.1 := by
    have hnd := hS.boundary_nodup
    rw [hB_split, List.map_cons, List.nodup_cons] at hnd
    intro h; apply hnd.1; rw [h, List.map_append]; exact List.mem_append_right _ (by simp)
  have hmate_s := glueMate_symm_of_unused hu0 huj hS.mate_symm
  have hflip_s := glueFlipFn_symm hu0 huj hS.mate_symm hS.flip_symm (f := glueFlip b0 bj true)
  have h_b0c : edgeStart ht_pos b0 ∈ v0 ∧ edgeEnd ht_pos b0 ∈ v1 := by
    have h0 := hS.boundary_corners ⟨0, by omega⟩
    have hm1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [b0, v0, v1, L, hm1] using h0
  have h_bjc : edgeStart ht_pos bj ∈ vj ∧ edgeEnd ht_pos bj ∈ vj1 := by
    have h0 := hS.boundary_corners ⟨p + 1, by omega⟩
    have hm1 : (p + 2) % L = p + 2 := Nat.mod_eq_of_lt (by omega)
    simpa [bj, vj, vj1, L, hm1] using h0
  let B' := arc1.reverse.map flipEdge ++ arc2
  let V' := ((v0 ∪ vj) :: ov1.reverse) ++ ((v1 ∪ vj1) :: ov2)
  let L' := S.closedVerts ++ V'
  have h_eq_state : crossNonAdj p S =
      { usedFaces   := S.usedFaces
        mate        := glueMate S.mate b0.1 bj.1
        flip        := glueFlipFn S.flip b0.1 bj.1 (glueFlip b0 bj true)
        boundary    := B'
        openVerts   := V'
        closedVerts := S.closedVerts } := by
    dsimp only [crossNonAdj]; simp [hcond, B', V', b0, arc1, bj, arc2, v0, v1, ov1, vj, vj1, ov2]
  have hperm_old : (S.closedVerts ++ S.openVerts).Perm (v0 :: vj :: v1 :: vj1 :: (S.closedVerts ++ ov1 ++ ov2)) := by
    rw [hV_split]
    refine List.perm_append_comm.trans ?_
    simp only [List.cons_append]
    refine List.Perm.cons v0 ?_
    have hp1' : (v1 :: (ov1 ++ vj :: vj1 :: (ov2 ++ S.closedVerts))).Perm
        (v1 :: (vj :: vj1 :: (S.closedVerts ++ ov1 ++ ov2))) := by
      refine List.Perm.cons v1 ?_
      have ha : (ov1 ++ (vj :: vj1 :: (ov2 ++ S.closedVerts))).Perm
          ((vj :: vj1 :: (ov2 ++ S.closedVerts)) ++ ov1) := List.perm_append_comm
      refine ha.trans ?_
      simp only [List.cons_append]
      refine List.Perm.cons vj (List.Perm.cons vj1 ?_)
      have hb1 : (ov2 ++ S.closedVerts ++ ov1).Perm ((S.closedVerts ++ ov1) ++ ov2) := by
        rw [List.append_assoc]; exact List.perm_append_comm
      exact hb1
    have hsw : (v1 :: vj :: vj1 :: (S.closedVerts ++ ov1 ++ ov2)).Perm
        (vj :: v1 :: vj1 :: (S.closedVerts ++ ov1 ++ ov2)) := List.Perm.swap _ _ _
    have hres := hp1'.trans hsw
    simpa [List.append_assoc] using hres
  have hdisj_old : (v0 :: vj :: v1 :: vj1 :: (S.closedVerts ++ ov1 ++ ov2)).Pairwise Disjoint :=
    hS.verts_disjoint.perm hperm_old (fun h => h.symm)
  have hdisj_merged : ((v0 ∪ vj) :: (v1 ∪ vj1) :: (S.closedVerts ++ ov1 ++ ov2)).Pairwise Disjoint := by
    have h1 := pairwise_disjoint_merge_head hdisj_old
    have h2 : (v1 :: (v0 ∪ vj) :: vj1 :: (S.closedVerts ++ ov1 ++ ov2)).Pairwise Disjoint :=
      h1.perm (List.Perm.swap _ _ _) (fun h => h.symm)
    have h3 : (v1 :: vj1 :: (v0 ∪ vj) :: (S.closedVerts ++ ov1 ++ ov2)).Pairwise Disjoint :=
      h2.perm (List.Perm.cons v1 (List.Perm.swap _ _ _)) (fun h => h.symm)
    have h4 := pairwise_disjoint_merge_head h3
    exact h4.perm (List.Perm.swap _ _ _) (fun h => h.symm)
  have hperm_L' : ((v0 ∪ vj) :: (v1 ∪ vj1) :: (S.closedVerts ++ ov1 ++ ov2)).Perm L' := by
    have h1 : (S.closedVerts ++ ov1 ++ ov2).Perm (S.closedVerts ++ ov1.reverse ++ ov2) :=
      (List.Perm.append_left S.closedVerts (List.reverse_perm ov1).symm).append_right ov2
    refine (List.Perm.cons _ (List.Perm.cons _ h1)).trans ?_
    have h2 : (S.closedVerts ++ ov1.reverse ++ ov2).Perm (ov1.reverse ++ (S.closedVerts ++ ov2)) := by
      have := (List.perm_append_comm (l₁ := S.closedVerts) (l₂ := ov1.reverse)).append_right ov2
      exact this.trans (by simp [List.append_assoc])
    refine (List.Perm.cons _ (List.Perm.cons _ h2)).trans ?_
    have h3 : ((v1 ∪ vj1) :: (ov1.reverse ++ (S.closedVerts ++ ov2))).Perm
        (ov1.reverse ++ (v1 ∪ vj1) :: (S.closedVerts ++ ov2)) := List.perm_middle.symm
    refine (List.Perm.cons _ h3).trans ?_
    refine (List.Perm.cons _ (List.Perm.append_left ov1.reverse (List.Perm.cons _ List.perm_append_comm))).trans ?_
    exact (show ((v0 ∪ vj) :: ov1.reverse ++ (v1 ∪ vj1) :: ov2) ++ S.closedVerts =
        (v0 ∪ vj) :: (ov1.reverse ++ (v1 ∪ vj1) :: (ov2 ++ S.closedVerts)) by simp [List.append_assoc]) ▸
      List.perm_append_comm
  have hdisj_L' : L'.Pairwise Disjoint := hdisj_merged.perm hperm_L' (fun h => h.symm)
  have hsub : ∀ C ∈ S.closedVerts ++ S.openVerts, ∃ C' ∈ L', C ⊆ C' := by
    intro C hC
    have hC' := hperm_old.subset hC
    simp only [List.mem_cons, List.mem_append] at hC'
    rcases hC' with rfl | rfl | rfl | rfl | (hc | ho1) | ho2
    · exact ⟨v0 ∪ vj, by simp [L', V'], Finset.subset_union_left⟩
    · exact ⟨v0 ∪ vj, by simp [L', V'], Finset.subset_union_right⟩
    · exact ⟨v1 ∪ vj1, by simp [L', V'], Finset.subset_union_left⟩
    · exact ⟨v1 ∪ vj1, by simp [L', V'], Finset.subset_union_right⟩
    · exact ⟨C, by simp [L', hc], Finset.Subset.rfl⟩
    · exact ⟨C, by simp [L', V', List.mem_reverse.mpr ho1], Finset.Subset.rfl⟩
    · exact ⟨C, by simp [L', V', ho2], Finset.Subset.rfl⟩
  have huniq : ∀ W ∈ L', ∀ x C', C' ∈ L' → x ∈ W → x ∈ C' → C' = W :=
    fun _ hW _ C' hC' hx hx' => pairwise_disjoint_mem_eq hdisj_L' hC' hW hx' hx
  have h_rev_map_fst : (arc1.reverse.map flipEdge).map Prod.fst = (arc1.map Prod.fst).reverse := by
    rw [List.map_map, ← List.map_reverse]
    rfl
  have hB'_len : B'.length = L - 2 := by simp [B', h_arc1_len, h_arc2_len]; omega
  have hV'_len : V'.length = L - 2 := by simp [V', h_ov1_len, h_ov2_len]; omega
  rw [h_eq_state]
  refine {
    len_eq := by dsimp only; rw [hV'_len, hB'_len]
    mate_symm := hmate_s
    mate_irrefl := glueMate_irrefl hb0_ne_bj hS.mate_irrefl
    flip_symm := hflip_s
    used_partition := fun s => by
      by_cases hs0 : s = b0.1
      · subst hs0; simp [glueMate, (hS.used_partition b0.1).mpr (Or.inr hb0_mem)]
      · by_cases hsj : s = bj.1
        · subst hsj
          refine ⟨fun _ => Or.inl (by simp [glueMate, hs0]), fun _ => (hS.used_partition bj.1).mpr (Or.inr hbj_mem)⟩
        · simp only [glueMate, hs0, hsj, ↓reduceIte]
          rw [hS.used_partition s, hB_split]
          simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append,
            B', h_rev_map_fst, List.mem_reverse, hs0, hsj, false_or]
    boundary_nodup := by
      have hnd := hS.boundary_nodup
      rw [hB_split, List.map_cons, List.nodup_cons, List.map_append, List.map_cons] at hnd
      have hnd_app := List.nodup_append.mp hnd.2
      have hnd_2 := List.nodup_cons.mp hnd_app.2.1
      simp only [B', List.map_append, h_rev_map_fst]
      rw [List.nodup_append]
      exact ⟨List.nodup_reverse.mpr hnd_app.1, hnd_2.2,
        fun x hx y hy => hnd_app.2.2 x (List.mem_reverse.mp hx) y (List.mem_cons_of_mem _ hy)⟩
    boundary_unmated := fun s hs => by
      have hnd := hS.boundary_nodup
      rw [hB_split, List.map_cons, List.nodup_cons, List.map_append, List.map_cons] at hnd
      have hs_in_app : s ∈ arc1.map Prod.fst ∨ s ∈ arc2.map Prod.fst := by
        simp only [B', List.map_append, h_rev_map_fst, List.mem_append, List.mem_reverse] at hs
        exact hs
      have hne0 : s ≠ b0.1 := fun h => hnd.1 (by
        rw [hB_split, List.map_cons] at *; subst h
        rcases hs_in_app with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
      have hnej : s ≠ bj.1 := by
        have hnd_app := List.nodup_append.mp hnd.2
        intro h; subst h
        rcases hs_in_app with h1 | h2
        · exact hnd_app.2.2 bj.1 h1 bj.1 (by simp) rfl
        · exact (List.nodup_cons.mp hnd_app.2.1).1 h2
      have hs_old : s ∈ S.boundary.map Prod.fst := by
        rw [hB_split, List.map_cons, List.map_append, List.map_cons]
        rcases hs_in_app with h1 | h2
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
      simp [glueMate, hne0, hnej, hS.boundary_unmated s hs_old]
    verts_nonempty := fun C' hC' => by
      change C' ∈ L' at hC'; simp only [L', V', List.mem_append, List.mem_cons, List.mem_reverse] at hC'
      rcases hC' with hc | ((rfl | ho1) | (rfl | ho2))
      · exact hS.verts_nonempty C' (by simp [hc])
      · exact (hS.verts_nonempty v0 (List.mem_append_right _ (List.getElem_mem _))).mono Finset.subset_union_left
      · exact hS.verts_nonempty C' (List.mem_append_right _ (by rw [hV_split]; simp [ho1]))
      · exact (hS.verts_nonempty v1 (List.mem_append_right _ (List.getElem_mem _))).mono Finset.subset_union_left
      · exact hS.verts_nonempty C' (List.mem_append_right _ (by rw [hV_split]; simp [ho2]))
    verts_disjoint := hdisj_L'
    verts_cover := fun c => by
      rw [hS.verts_cover c]
      constructor
      · rintro ⟨C, hC, hcC⟩; rcases hsub C hC with ⟨C', hC', hCC'⟩; exact ⟨C', hC', hCC' hcC⟩
      · rintro ⟨C', hC', hc'⟩
        change C' ∈ L' at hC'; simp only [L', V', List.mem_append, List.mem_cons, List.mem_reverse] at hC'
        rcases hC' with hc | ((rfl | ho1) | (rfl | ho2))
        · exact ⟨C', by simp [hc], hc'⟩
        · rcases Finset.mem_union.mp hc' with h0 | hj
          · exact ⟨v0, List.mem_append_right _ (List.getElem_mem _), h0⟩
          · exact ⟨vj, List.mem_append_right _ (List.getElem_mem _), hj⟩
        · exact ⟨C', List.mem_append_right _ (by rw [hV_split]; simp [ho1]), hc'⟩
        · rcases Finset.mem_union.mp hc' with h1 | hj1
          · exact ⟨v1, List.mem_append_right _ (List.getElem_mem _), h1⟩
          · exact ⟨vj1, List.mem_append_right _ (List.getElem_mem _), hj1⟩
        · exact ⟨C', List.mem_append_right _ (by rw [hV_split]; simp [ho2]), hc'⟩
    boundary_corners := fun k => by
      rcases k with ⟨kv, hk⟩
      dsimp only at hk
      have hkv : kv < L - 2 := by rw [← hB'_len]; exact hk
      have h_b_arc1 : ∀ i (hi : i < p),
          B'[i]'(by omega) = flipEdge (S.boundary[p - i]'(by omega)) := fun i hi => by
        dsimp only [B']
        rw [List.getElem_append_left (by simp [h_arc1_len]; omega),
            List.getElem_map, List.getElem_reverse]
        simp only [arc1, List.getElem_take, List.getElem_drop, h_arc1_len]
        congr 2; omega
      have h_b_arc2 : ∀ j (hj : j < L - p - 2),
          B'[p + j]'(by omega) = S.boundary[p + 2 + j]'(by omega) := fun j hj => by
        dsimp only [B']
        rw [List.getElem_append_right (by simp [h_arc1_len])]
        simp only [List.length_map, List.length_reverse, h_arc1_len, Nat.add_sub_cancel_left,
          arc2, List.getElem_drop]
      have h_v_0 : V'[0]'(by omega) = v0 ∪ vj := by simp [V']
      have h_v_p : V'[p]'(by omega) = v1 ∪ vj1 := by
        dsimp only [V']
        rw [List.getElem_append_right (by simp [h_ov1_len]; omega)]
        have hidx : p - ((v0 ∪ vj) :: ov1.reverse).length = 0 := by simp [h_ov1_len]; omega
        simp only [hidx, List.getElem_cons_zero]
      have h_v_mid : ∀ i (hi1 : 1 ≤ i) (hi2 : i < p),
          V'[i]'(by omega) = S.openVerts[p + 1 - i]'(by have := hS.len_eq; omega) := fun i hi1 hi2 => by
        dsimp only [V']
        rw [List.getElem_append_left (by simp [h_ov1_len]; omega)]
        cases i with
        | zero => omega
        | succ i' =>
          simp only [List.getElem_cons_succ, List.getElem_reverse, ov1, List.getElem_take,
            List.getElem_drop, h_ov1_len]
          congr 1; omega
      have hge : ∀ {α : Type _} (xs : List α) (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
          i = j → xs[i]'hi = xs[j]'hj := by intro _ _ _ _ _ _ h; subst h; rfl
      have h_v_tail : ∀ j (hj1 : 1 ≤ j) (hj2 : j < L - p - 2),
          V'[p + j]'(by omega) = S.openVerts[p + 2 + j]'(by have := hS.len_eq; omega) := fun j hj1 hj2 => by
        dsimp only [V']
        rw [List.getElem_append_right (by simp [h_ov1_len]; omega)]
        have hidx : p + j - ((v0 ∪ vj) :: ov1.reverse).length = j := by simp [h_ov1_len]; omega
        rw [hge ((v1 ∪ vj1) :: ov2) _ j _ (by simp [h_ov2_len]; omega) hidx]
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ, ov2, List.getElem_drop]
          congr 1; omega
      have hmod_lt : (kv + 1) % B'.length < V'.length := by
        rw [hV'_len, ← hB'_len]; exact Nat.mod_lt _ (by omega)
      by_cases hlt : kv < p
      · have horig := hS.boundary_corners ⟨p - kv, by omega⟩
        have hm_orig : (p - kv + 1) % S.boundary.length = p + 1 - kv := by
          rw [show p - kv + 1 = p + 1 - kv by omega, Nat.mod_eq_of_lt (by omega)]
        constructor
        · change edgeStart ht_pos (B'[kv]'(by omega)) ∈ V'[kv]'(by omega)
          rw [h_b_arc1 kv hlt, edgeStart_flipEdge]
          have hmem : edgeEnd ht_pos (S.boundary[p - kv]'(by omega)) ∈
              S.openVerts[p + 1 - kv]'(by have := hS.len_eq; omega) := by simpa [hm_orig] using horig.2
          by_cases hk0 : kv = 0
          · subst hk0; rw [h_v_0]; exact Finset.mem_union_right _ hmem
          · rw [h_v_mid kv (by omega) hlt]; exact hmem
        · change edgeEnd ht_pos (B'[kv]'(by omega)) ∈ V'[(kv + 1) % B'.length]'hmod_lt
          rw [h_b_arc1 kv hlt, edgeEnd_flipEdge]
          have hmem : edgeStart ht_pos (S.boundary[p - kv]'(by omega)) ∈
              S.openVerts[p - kv]'(by have := hS.len_eq; omega) := by simpa using horig.1
          have hmod_new : (kv + 1) % B'.length = kv + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hge V' _ (kv + 1) hmod_lt (by omega) hmod_new]
          by_cases hlast : kv + 1 = p
          · rw [hge V' (kv + 1) p (by omega) (by omega) hlast, h_v_p]
            exact Finset.mem_union_left _ (by simpa [show p - kv = 1 by omega] using hmem)
          · rw [h_v_mid (kv + 1) (by omega) (by omega)]
            simpa [show p + 1 - (kv + 1) = p - kv by omega] using hmem
      · let j := kv - p
        have hkv_eq : kv = p + j := by omega
        have hj_lt : j < L - p - 2 := by omega
        have horig := hS.boundary_corners ⟨p + 2 + j, by omega⟩
        constructor
        · change edgeStart ht_pos (B'[kv]'(by omega)) ∈ V'[kv]'(by omega)
          rw [show B'[kv]'(by omega) = S.boundary[p + 2 + j]'(by omega) by simpa [hkv_eq] using h_b_arc2 j hj_lt]
          have hmem : edgeStart ht_pos (S.boundary[p + 2 + j]'(by omega)) ∈
              S.openVerts[p + 2 + j]'(by have := hS.len_eq; omega) := by simpa using horig.1
          by_cases hj0 : j = 0
          · have hk_eq_p : kv = p := by omega
            rw [hge V' kv p (by omega) (by omega) hk_eq_p, h_v_p]
            exact Finset.mem_union_right _ (by simpa [hj0] using hmem)
          · rw [hge V' kv (p + j) (by omega) (by omega) hkv_eq, h_v_tail j (by omega) hj_lt]; exact hmem
        · change edgeEnd ht_pos (B'[kv]'(by omega)) ∈ V'[(kv + 1) % B'.length]'hmod_lt
          rw [show B'[kv]'(by omega) = S.boundary[p + 2 + j]'(by omega) by simpa [hkv_eq] using h_b_arc2 j hj_lt]
          by_cases hlast : j + 1 < L - p - 2
          · have hmod_new : (kv + 1) % B'.length = p + (j + 1) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hm_orig : (p + 2 + j + 1) % S.boundary.length = p + 2 + (j + 1) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hge V' _ (p + (j + 1)) hmod_lt (by omega) hmod_new, h_v_tail (j + 1) (by omega) hlast]
            exact (hge S.openVerts _ (p + 2 + (j + 1)) (by have := hS.len_eq; rw [hm_orig]; omega)
              (by have := hS.len_eq; omega) hm_orig) ▸ horig.2
          · have hmod_new : (kv + 1) % B'.length = 0 := by
              have : kv + 1 = B'.length := by omega
              rw [this, Nat.mod_self]
            have hm_orig : (p + 2 + j + 1) % S.boundary.length = 0 := by
              have : p + 2 + j + 1 = S.boundary.length := by omega
              rw [this, Nat.mod_self]
            rw [hge V' _ 0 hmod_lt (by omega) hmod_new, h_v_0]
            exact Finset.mem_union_left _ (by simpa [hm_orig] using horig.2)
    m2_respects := m2_respects_glue ht_pos S hS b0 bj true hu0 huj L' hdisj_L' hsub
      (fun C' hC' => by
        simp only [↓reduceIte]
        have hW : v0 ∪ vj ∈ L' := by simp [L', V']
        exact ⟨fun h => by
            rw [huniq _ hW _ C' hC' (Finset.mem_union_left _ h_b0c.1) h]
            exact Finset.mem_union_right _ h_bjc.1,
          fun h => by
            rw [huniq _ hW _ C' hC' (Finset.mem_union_right _ h_bjc.1) h]
            exact Finset.mem_union_left _ h_b0c.1⟩)
      (fun C' hC' => by
        simp only [↓reduceIte]
        have hW : v1 ∪ vj1 ∈ L' := by simp [L', V']
        exact ⟨fun h => by
            rw [huniq _ hW _ C' hC' (Finset.mem_union_left _ h_b0c.2) h]
            exact Finset.mem_union_right _ h_bjc.2,
          fun h => by
            rw [huniq _ hW _ C' hC' (Finset.mem_union_right _ h_bjc.2) h]
            exact Finset.mem_union_left _ h_b0c.2⟩)
    verts_orbit := by
      intro C' hC' c₁ h1 c₂ h2
      change C' ∈ L' at hC'; simp only [L', V', List.mem_append, List.mem_cons, List.mem_reverse] at hC'
      rcases hC' with hc | ((rfl | ho1) | (rfl | ho2))
      · exact sameCornerOrbit_mono_glue ht_pos hu0 huj (hS.verts_orbit C' (by simp [hc]) c₁ h1 c₂ h2)
      · have hlink : SameCornerOrbit ht_pos (glueMate S.mate b0.1 bj.1)
            (glueFlipFn S.flip b0.1 bj.1 (glueFlip b0 bj true))
            (edgeStart ht_pos b0) (edgeStart ht_pos bj) := by
          have := cornerStep_glue_start ht_pos S.mate S.flip b0 bj true
          exact Relation.ReflTransGen.single (by simpa using this)
        exact orbit_union_of_link ht_pos hmate_s hflip_s
          (fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 huj
            (hS.verts_orbit v0 (List.mem_append_right _ (List.getElem_mem _)) x hx y hy))
          (fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 huj
            (hS.verts_orbit vj (List.mem_append_right _ (List.getElem_mem _)) x hx y hy))
          h_b0c.1 h_bjc.1 hlink c₁ h1 c₂ h2
      · exact sameCornerOrbit_mono_glue ht_pos hu0 huj
          (hS.verts_orbit C' (List.mem_append_right _ (by rw [hV_split]; simp [ho1])) c₁ h1 c₂ h2)
      · have hlink : SameCornerOrbit ht_pos (glueMate S.mate b0.1 bj.1)
            (glueFlipFn S.flip b0.1 bj.1 (glueFlip b0 bj true))
            (edgeEnd ht_pos b0) (edgeEnd ht_pos bj) := by
          have := cornerStep_glue_end ht_pos S.mate S.flip b0 bj true
          exact Relation.ReflTransGen.single (by simpa using this)
        exact orbit_union_of_link ht_pos hmate_s hflip_s
          (fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 huj
            (hS.verts_orbit v1 (List.mem_append_right _ (List.getElem_mem _)) x hx y hy))
          (fun x hx y hy => sameCornerOrbit_mono_glue ht_pos hu0 huj
            (hS.verts_orbit vj1 (List.mem_append_right _ (List.getElem_mem _)) x hx y hy))
          h_b0c.2 h_bjc.2 hlink c₁ h1 c₂ h2
      · exact sameCornerOrbit_mono_glue ht_pos hu0 huj
          (hS.verts_orbit C' (List.mem_append_right _ (by rw [hV_split]; simp [ho2])) c₁ h1 c₂ h2)
    used_connected := fun c₁ c₂ h1 h2 =>
      sameAllOrbit_mono_glue ht_pos hu0 huj (hS.used_connected c₁ c₂ h1 h2)
  }

lemma crossNonAdj_spec {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (p : ℕ) (S : OnlineState t) (hS : S.Valid ht_pos)
    (hp1 : 1 ≤ p) (hp2 : p + 2 < S.boundary.length) :
    (crossNonAdj p S).usedFaces = S.usedFaces ∧
    (crossNonAdj p S).boundary.length = S.boundary.length - 2 ∧
    (crossNonAdj p S).closedVerts = S.closedVerts ∧
    (crossNonAdj p S).openVerts.map Finset.card =
      ((S.openVerts[0]'(by have := hS.len_eq; omega)).card +
       (S.openVerts[p + 1]'(by have := hS.len_eq; omega)).card) ::
      (((S.openVerts.drop 2).take (p - 1)).map Finset.card).reverse ++
      ((S.openVerts[1]'(by have := hS.len_eq; omega)).card +
       (S.openVerts[p + 2]'(by have := hS.len_eq; omega)).card) ::
      (S.openVerts.drop (p + 3)).map Finset.card := by
  have hcond : 1 ≤ p ∧ p + 2 < S.boundary.length ∧ S.openVerts.length = S.boundary.length :=
    ⟨hp1, hp2, hS.len_eq⟩
  let v0 := S.openVerts[0]'(by have := hS.len_eq; omega)
  let v1 := S.openVerts[1]'(by have := hS.len_eq; omega)
  let vj := S.openVerts[p + 1]'(by have := hS.len_eq; omega)
  let vj1 := S.openVerts[p + 2]'(by have := hS.len_eq; omega)
  have hd : S.openVerts.Pairwise Disjoint :=
    (List.pairwise_append.mp hS.verts_disjoint).2.1
  have h0j : Disjoint v0 vj := by
    have := List.pairwise_iff_getElem.mp hd 0 (p + 1) (by have := hS.len_eq; omega) (by have := hS.len_eq; omega) (by omega)
    exact this
  have h1j1 : Disjoint v1 vj1 := by
    have := List.pairwise_iff_getElem.mp hd 1 (p + 2) (by have := hS.len_eq; omega) (by have := hS.len_eq; omega) (by omega)
    exact this
  refine ⟨by dsimp [crossNonAdj]; simp [hcond],
          by dsimp [crossNonAdj]; simp [hcond]; omega,
          by dsimp [crossNonAdj]; simp [hcond], ?_⟩
  dsimp only [crossNonAdj]; rw [dif_pos hcond]
  simp only [List.map_append, List.map_cons, List.map_reverse]
  dsimp only [v0, v1, vj, vj1] at h0j h1j1
  rw [Finset.card_union_of_disjoint h0j, Finset.card_union_of_disjoint h1j1]

/-! ### 8. `rotateN` spec helpers -/

lemma rotateN_usedFaces {m : ℕ} {t : Fin m → ℕ} (k : ℕ) (S : OnlineState t) :
    (rotateN k S).usedFaces = S.usedFaces := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    change (rotateN k (rotateOne S)).usedFaces = S.usedFaces
    rw [ih, rotateOne_usedFaces]

lemma rotateN_closedVerts {m : ℕ} {t : Fin m → ℕ} (k : ℕ) (S : OnlineState t) :
    (rotateN k S).closedVerts = S.closedVerts := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    change (rotateN k (rotateOne S)).closedVerts = S.closedVerts
    rw [ih, rotateOne_closedVerts]

lemma rotateN_boundary_len {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (k : ℕ) (S : OnlineState t) (hS : S.Valid ht_pos) :
    (rotateN k S).boundary.length = S.boundary.length := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    change (rotateN k (rotateOne S)).boundary.length = S.boundary.length
    rw [ih (rotateOne S) (rotateOne_valid ht_pos S hS), rotateOne_boundary_len S hS.len_eq]

lemma rotateOne_openCards_eq {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (S : OnlineState t) (hS : S.Valid ht_pos) :
    (rotateOne S).openVerts.map Finset.card = (S.openVerts.map Finset.card).rotate 1 := by
  rw [rotateOne_openCards]
  rcases hb : S.boundary with _ | ⟨b, bs⟩
  · rcases hv : S.openVerts with _ | _
    · simp
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
  · rcases hv : S.openVerts with _ | ⟨v, vs⟩
    · have := hS.len_eq; rw [hb, hv] at this; simp at this
    · simp [List.rotate_cons_succ]

lemma rotateN_openCards {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (k : ℕ) (S : OnlineState t) (hS : S.Valid ht_pos) :
    (rotateN k S).openVerts.map Finset.card = (S.openVerts.map Finset.card).rotate k := by
  induction k generalizing S with
  | zero => simp [rotateN]
  | succ k ih =>
    change (rotateN k (rotateOne S)).openVerts.map Finset.card = _
    rw [ih (rotateOne S) (rotateOne_valid ht_pos S hS), rotateOne_openCards_eq ht_pos S hS,
        List.rotate_rotate, Nat.add_comm]

lemma openCards_eq_cons_implies {m : ℕ} {t : Fin m → ℕ}
    {S : OnlineState t} {a b c : ℕ} {xs : List ℕ}
    (h : S.openVerts.map Finset.card = a :: b :: c :: xs) :
    ∃ v0 v1 v2 vrest, S.openVerts = v0 :: v1 :: v2 :: vrest ∧
      v0.card = a ∧ v1.card = b ∧ v2.card = c ∧ vrest.map Finset.card = xs := by
  rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vrest⟩⟩⟩ <;> simp_all

lemma openCards_eq_two_implies {m : ℕ} {t : Fin m → ℕ}
    {S : OnlineState t} {a b : ℕ} {xs : List ℕ}
    (h : S.openVerts.map Finset.card = a :: b :: xs) :
    ∃ v0 v1 vrest, S.openVerts = v0 :: v1 :: vrest ∧
      v0.card = a ∧ v1.card = b ∧ vrest.map Finset.card = xs := by
  rcases hv : S.openVerts with _ | ⟨v0, _ | ⟨v1, vrest⟩⟩ <;> simp_all

/-! ### 9. Theorem 3A: `(6^n) × (3^{2n})` and dual `(3^{2n}) × (6^n)` for ALL `n ≥ 3` -/

private lemma reg6_3_step {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (j1 j2 : Fin m) (hj1 : t j1 = 3) (hj2 : t j2 = 3) (hne : j1 ≠ j2)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hu1 : j1 ∉ S.usedFaces) (hu2 : j2 ∉ S.usedFaces)
    (hcards : S.openVerts.map Finset.card = [4, 2]) :
    ∃ S' : OnlineState t, S'.Valid ht_pos ∧
      S'.usedFaces = insert j2 (insert j1 S.usedFaces) ∧
      S'.openVerts.map Finset.card = [4, 2] ∧
      S'.closedVerts.map Finset.card = 6 :: S.closedVerts.map Finset.card := by
  have hL0 : S.boundary.length = 2 := by
    have := hS.len_eq; have hc := congrArg List.length hcards; simp at hc; omega
  have h1 : 2 ≤ t j1 := by omega
  have h2 : 2 ≤ t j2 := by omega
  let S1 := attachFace j1 h1 S
  have hS1 : S1.Valid ht_pos := attachFace_valid ht_pos j1 h1 S hS hu1 (by omega)
  have hsp1 := attachFace_spec ht_pos j1 h1 S hS hu1 (by omega)
  rcases openCards_eq_two_implies hcards with ⟨v0, v1, vr, hv0, hc0, hc1, hvr⟩
  have hcards1 : S1.openVerts.map Finset.card = [5, 1, 3] := by
    have := hsp1.2.2.2 v0 v1 vr hv0
    simp only [hj1, hc0, hc1] at this
    have hvr' : vr = [] := List.eq_nil_of_map_eq_nil hvr
    subst hvr'; simpa using this
  have hL1 : S1.boundary.length = 3 := by rw [hsp1.2.1, hL0, hj1]
  have hu2' : j2 ∉ S1.usedFaces := by rw [hsp1.1, Finset.mem_insert]; exact not_or.mpr ⟨hne.symm, hu2⟩
  let S2 := attachFace j2 h2 S1
  have hS2 : S2.Valid ht_pos := attachFace_valid ht_pos j2 h2 S1 hS1 hu2' (by omega)
  have hsp2 := attachFace_spec ht_pos j2 h2 S1 hS1 hu2' (by omega)
  rcases openCards_eq_cons_implies hcards1 with ⟨w0, w1, w2, wr, hw0, hw0c, hw1c, hw2c, hwr⟩
  have hcards2 : S2.openVerts.map Finset.card = [6, 1, 2, 3] := by
    have := hsp2.2.2.2 w0 w1 (w2 :: wr) hw0
    have hwr' : wr = [] := List.eq_nil_of_map_eq_nil hwr
    subst hwr'; simp [hj2, hw0c, hw1c, hw2c] at this; simpa using this
  have hL2 : S2.boundary.length = 4 := by rw [hsp2.2.1, hL1, hj2]
  let S3 := rotateN 3 S2
  have hS3 : S3.Valid ht_pos := rotateN_valid ht_pos 3 S2 hS2
  have hcards3 : S3.openVerts.map Finset.card = [3, 6, 1, 2] := by
    rw [rotateN_openCards ht_pos 3 S2 hS2, hcards2]; decide
  have hL3 : S3.boundary.length = 4 := by rw [rotateN_boundary_len ht_pos 3 S2 hS2, hL2]
  let S4 := foldZero S3
  have hS4 : S4.Valid ht_pos := foldZero_valid ht_pos S3 hS3 (by omega)
  have hsp4 := foldZero_spec ht_pos S3 hS3 (by omega)
  rcases openCards_eq_cons_implies hcards3 with ⟨u0, u1, u2, ur, hu0, hu0c, hu1c, hu2c, hur⟩
  have hfc := hsp4.2.2 u0 u1 u2 ur hu0
  refine ⟨S4, hS4, ?_, ?_, ?_⟩
  · rw [hsp4.1, rotateN_usedFaces, hsp2.1, hsp1.1]
  · rw [hfc.1, hu0c, hu2c, hur]
  · rw [hfc.2, hu1c, rotateN_closedVerts, hsp2.2.2.1, hsp1.2.2.1]

private lemma reg6_3_loop {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (ht3 : ∀ j, t j = 3)
    (fs : List (Fin m)) (hnd : fs.Nodup) (heven : fs.length % 2 = 0)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hdisj : ∀ j ∈ fs, j ∉ S.usedFaces)
    (hcards : S.openVerts.map Finset.card = [4, 2]) :
    ∃ S' : OnlineState t, S'.Valid ht_pos ∧
      S'.usedFaces = S.usedFaces ∪ fs.toFinset ∧
      S'.openVerts.map Finset.card = [4, 2] ∧
      S'.closedVerts.map Finset.card = List.replicate (fs.length / 2) 6 ++ S.closedVerts.map Finset.card := by
  induction hlen : fs.length using Nat.strong_induction_on generalizing fs S with
  | _ k ih =>
    match fs with
    | [] =>
      have hk0 : k = 0 := by simpa using hlen.symm
      subst hk0; exact ⟨S, hS, by simp, hcards, by simp⟩
    | [_] => exact absurd heven (by simp)
    | j1 :: j2 :: rest =>
      rw [List.nodup_cons, List.nodup_cons] at hnd
      have hne : j1 ≠ j2 := fun h => hnd.1 (by simp [h])
      rcases reg6_3_step ht_pos j1 j2 (ht3 j1) (ht3 j2) hne S hS
        (hdisj j1 (by simp)) (hdisj j2 (by simp)) hcards with ⟨S1, hS1, hu1, hc1, hcl1⟩
      have hdisj' : ∀ j ∈ rest, j ∉ S1.usedFaces := by
        intro j hj; rw [hu1, Finset.mem_insert, Finset.mem_insert]; push Not
        exact ⟨fun h => hnd.2.1 (h ▸ hj),
               fun h => hnd.1 (List.mem_cons_of_mem _ (h ▸ hj)),
               hdisj j (by simp [hj])⟩
      have hrest_len : rest.length < k := by simp at hlen; omega
      have hrest_even : rest.length % 2 = 0 := by simp at heven; omega
      rcases ih rest.length hrest_len rest hnd.2.2 hrest_even S1 hS1 hdisj' hc1 rfl
        with ⟨S', hS', hu', hc', hcl'⟩
      refine ⟨S', hS', ?_, hc', ?_⟩
      · rw [hu', hu1]; ext x; simp [or_left_comm, or_comm, or_assoc]
      · rw [hcl', hcl1]
        have hd : k / 2 = rest.length / 2 + 1 := by simp at hlen; omega
        rw [hd, List.replicate_succ', List.append_assoc]; simp

/-- Theorem 3A: Unconditional realizability of `(6^n) × (3^{2n})` for all `n ≥ 3`. -/
theorem realizes_reg6_3 {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → ℕ) (t : Fin (2 * n) → ℕ)
    (hd6 : ∀ i, d i = 6) (ht3 : ∀ j, t j = 3) :
    ∃ M : FlagMap (3 * n), HasDegrees M d t := by
  have ht_pos : ∀ j, 0 < t j := fun j => by rw [ht3 j]; omega
  have ht_sum : (∑ j, t j) = 2 * (3 * n) := by simp [ht3]; ring
  let j0 : Fin (2 * n) := ⟨0, by omega⟩
  let j1 : Fin (2 * n) := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; simp [j0, j1] at h
  let fs : List (Fin (2 * n)) := ((Finset.univ.erase j0).erase j1).toList
  have hfs_nd : fs.Nodup := Finset.nodup_toList _
  have hfs_len : fs.length = 2 * n - 2 := by
    change ((Finset.univ.erase j0).erase j1).toList.length = 2 * n - 2
    rw [Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    omega
  have hfs_even : fs.length % 2 = 0 := by omega
  let S0 := initState ht_pos j0
  have hS0 : S0.Valid ht_pos := initState_valid ht_pos j0
  have hsp0 := initState_spec ht_pos j0
  have hj1_unused : j1 ∉ S0.usedFaces := by rw [hsp0.1]; simp [hj01.symm]
  have h1_ge2 : 2 ≤ t j1 := by rw [ht3 j1]; omega
  let S1 := attachFace j1 h1_ge2 S0
  have hS1 : S1.Valid ht_pos := attachFace_valid ht_pos j1 h1_ge2 S0 hS0 hj1_unused (by rw [hsp0.2.1, ht3 j0]; omega)
  have hsp1 := attachFace_spec ht_pos j1 h1_ge2 S0 hS0 hj1_unused (by rw [hsp0.2.1, ht3 j0]; omega)
  have hcards0 : S0.openVerts.map Finset.card = [1, 1, 1] := by rw [hsp0.2.2.1, ht3 j0]; rfl
  rcases openCards_eq_cons_implies hcards0 with ⟨v0, v1, v2, vr, hv0, hc0, hc1, hc2, hvr⟩
  have hcards1 : S1.openVerts.map Finset.card = [2, 1, 2, 1] := by
    have hvr' : vr = [] := List.eq_nil_of_map_eq_nil hvr
    subst hvr'; have := hsp1.2.2.2 v0 v1 [v2] hv0; simp [ht3 j1, hc0, hc1, hc2] at this; simpa using this
  let S2 := rotateN 1 S1
  have hS2 : S2.Valid ht_pos := rotateN_valid ht_pos 1 S1 hS1
  have hcards2 : S2.openVerts.map Finset.card = [1, 2, 1, 2] := by
    rw [rotateN_openCards ht_pos 1 S1 hS1, hcards1]; decide
  have hL2 : S2.boundary.length = 4 := by
    have := hS2.len_eq; have hc := congrArg List.length hcards2; simp at hc; omega
  let S3 := crossAdjZero S2
  have hS3 : S3.Valid ht_pos := crossAdjZero_valid ht_pos S2 hS2 (by omega)
  have hsp3 := crossAdjZero_spec ht_pos S2 hS2 (by omega)
  rcases openCards_eq_cons_implies hcards2 with ⟨w0, w1, w2, wr, hw0, hw0c, hw1c, hw2c, hwr⟩
  have hcards3 : S3.openVerts.map Finset.card = [4, 2] := by
    have := hsp3.2.2.2 w0 w1 w2 wr hw0; rw [this, hw0c, hw1c, hw2c, hwr]
  have hcl3 : S3.closedVerts = [] := by rw [hsp3.2.2.1, rotateN_closedVerts, hsp1.2.2.1, hsp0.2.2.2]
  have hu3 : S3.usedFaces = {j0, j1} := by
    rw [hsp3.1, rotateN_usedFaces, hsp1.1, hsp0.1]; ext x; simp [or_comm]
  have hdisj : ∀ j ∈ fs, j ∉ S3.usedFaces := by
    intro j hj; rw [hu3]; simp only [fs, Finset.mem_toList, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hj ⊢; push Not; exact ⟨hj.2.1, hj.1⟩
  rcases reg6_3_loop ht_pos ht3 fs hfs_nd hfs_even S3 hS3 hdisj hcards3
    with ⟨S4, hS4, hu4, hc4, hcl4⟩
  have hu4_univ : S4.usedFaces = Finset.univ := by
    ext j; simp only [Finset.mem_univ, iff_true, hu4, hu3, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, List.mem_toFinset, fs, Finset.mem_toList, Finset.mem_erase]
    by_cases h0 : j = j0
    · left; left; exact h0
    · by_cases h1 : j = j1
      · left; right; exact h1
      · right; exact ⟨h1, h0, trivial⟩
  have hL4 : S4.boundary.length = 2 := by
    have := hS4.len_eq; have hc := congrArg List.length hc4; simp at hc; omega
  let S5 := closeTwisted S4
  have hS5 : S5.Valid ht_pos := closeTwisted_valid ht_pos S4 hS4 hL4
  have hsp5 := closeTwisted_spec ht_pos S4 hS4 hL4
  have hcl4_eq : S4.closedVerts.map Finset.card = List.replicate (n - 1) 6 := by
    rw [hcl4, hcl3, hfs_len]; simp [show (2 * n - 2) / 2 = n - 1 by omega]
  have hcl5_len : S5.closedVerts.length = n := by
    rw [hsp5.2.2.2]
    have := congrArg List.length hcl4_eq; simp at this; omega
  have hcl5_tail : ∃ v, S5.closedVerts = v :: S4.closedVerts := by
    rcases hb : S4.boundary with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
    · rw [hb] at hL4; simp at hL4
    · rw [hb] at hL4; simp at hL4
    · rcases hv : S4.openVerts with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
      · have := hS4.len_eq; rw [hb, hv] at this; simp at this
      · have := hS4.len_eq; rw [hb, hv] at this; simp at this
      · exact ⟨u0 ∪ u1, by dsimp [S5, closeTwisted]; rw [hb, hv]⟩
      · have := hS4.len_eq; rw [hb, hv] at this; simp at this
    · rw [hb] at hL4; simp at hL4
  rcases hcl5_tail with ⟨v, hv⟩
  have hsum5 := OnlineState.sum_cards_eq ht_pos S5 hS5
  rw [hsp5.1, hu4_univ, ht_sum, hsp5.2.2.1, hv, List.map_cons, List.sum_cons, hcl4_eq] at hsum5
  simp only [List.sum_replicate, smul_eq_mul, List.map_nil, List.sum_nil, add_zero] at hsum5
  have hv6 : v.card = 6 := by omega
  have hperm : (S5.closedVerts.map Finset.card).Perm (List.ofFn d) := by
    rw [hv, List.map_cons, hcl4_eq, hv6, show 6 :: List.replicate (n - 1) 6 = List.replicate n 6 by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, List.replicate_succ]]
    rw [show List.ofFn d = List.replicate n 6 by
      apply List.ext_getElem <;> simp [hd6]]
  exact OnlineState.toFlagMap_perm ht_pos ht_sum S5 hS5 hsp5.2.1 (hsp5.1.trans hu4_univ) hperm

/-- Dual of Theorem 3A: `(3^{2n}) × (6^n)` for all `n ≥ 3`. -/
theorem realizes_reg3_6 {n : ℕ} (hn : 3 ≤ n)
    (d : Fin (2 * n) → ℕ) (t : Fin n → ℕ)
    (hd3 : ∀ i, d i = 3) (ht6 : ∀ j, t j = 6) :
    ∃ M : FlagMap (3 * n), HasDegrees M d t :=
  exists_dual (realizes_reg6_3 hn t d ht6 hd3)

/-! ### 10. Theorem 3B: `(4^n) × (4^n)` for ALL `n ≥ 3` -/

private lemma reg4_4_attach_loop {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (ht4 : ∀ j, t j = 4) (fs : List (Fin m)) (hnd : fs.Nodup)
    (k : ℕ) (S : OnlineState t) (hS : S.Valid ht_pos)
    (hdisj : ∀ j ∈ fs, j ∉ S.usedFaces)
    (hcards : S.openVerts.map Finset.card =
      [1, 1] ++ List.replicate k 2 ++ [1, 1] ++ List.replicate k 2) :
    ∃ S' : OnlineState t, S'.Valid ht_pos ∧
      S'.usedFaces = S.usedFaces ∪ fs.toFinset ∧
      S'.closedVerts = S.closedVerts ∧
      S'.openVerts.map Finset.card =
        [1, 1] ++ List.replicate (k + fs.length) 2 ++ [1, 1] ++ List.replicate (k + fs.length) 2 := by
  induction fs generalizing k S with
  | nil => exact ⟨S, hS, by simp, rfl, by simpa using hcards⟩
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    have hj : 2 ≤ t j := by rw [ht4 j]; omega
    have hL : 2 ≤ S.boundary.length := by
      have := hS.len_eq; have hc := congrArg List.length hcards; simp at hc; omega
    let S1 := attachFace j hj S
    have hS1 : S1.Valid ht_pos := attachFace_valid ht_pos j hj S hS (hdisj j (by simp)) (by omega)
    have hsp1 := attachFace_spec ht_pos j hj S hS (hdisj j (by simp)) hL
    rcases openCards_eq_two_implies (by simpa using hcards :
        S.openVerts.map Finset.card = 1 :: 1 :: (List.replicate k 2 ++ [1, 1] ++ List.replicate k 2))
      with ⟨v0, v1, vr, hv0, hc0, hc1, hvr⟩
    have hcards1 : S1.openVerts.map Finset.card =
        [2, 1, 1] ++ List.replicate (k + 1) 2 ++ [1, 1] ++ List.replicate k 2 := by
      have := hsp1.2.2.2 v0 v1 vr hv0
      rw [this, ht4 j, hc0, hc1, hvr]; simp [List.replicate_succ, List.append_assoc]
    let S2 := rotateN 1 S1
    have hS2 : S2.Valid ht_pos := rotateN_valid ht_pos 1 S1 hS1
    have hcards2 : S2.openVerts.map Finset.card =
        [1, 1] ++ List.replicate (k + 1) 2 ++ [1, 1] ++ List.replicate (k + 1) 2 := by
      rw [rotateN_openCards ht_pos 1 S1 hS1, hcards1]
      simp [List.rotate_cons_succ, List.replicate_succ', List.append_assoc]
    have hdisj' : ∀ j' ∈ rest, j' ∉ S2.usedFaces := by
      intro j' hj'; rw [rotateN_usedFaces, hsp1.1, Finset.mem_insert]; push Not
      exact ⟨fun h => hnd.1 (h ▸ hj'), hdisj j' (by simp [hj'])⟩
    rcases ih hnd.2 (k + 1) S2 hS2 hdisj' hcards2 with ⟨S', hS', hu', hcl', hc'⟩
    refine ⟨S', hS', ?_, ?_, ?_⟩
    · rw [hu', rotateN_usedFaces, hsp1.1]; ext x; simp [or_left_comm, or_comm, or_assoc]
    · rw [hcl', rotateN_closedVerts, hsp1.2.2.1]
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc'

private lemma reg4_4_fold_loop {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (k : ℕ) (S : OnlineState t) (hS : S.Valid ht_pos)
    (hcards : S.openVerts.map Finset.card =
      [4] ++ List.replicate k 2 ++ [1, 2, 1] ++ List.replicate k 2) :
    ∃ S' : OnlineState t, S'.Valid ht_pos ∧
      S'.usedFaces = S.usedFaces ∧
      S'.openVerts.map Finset.card = [4, 1, 2, 1] ∧
      S'.closedVerts.map Finset.card = List.replicate k 4 ++ S.closedVerts.map Finset.card := by
  induction k generalizing S with
  | zero => exact ⟨S, hS, rfl, by simpa using hcards, by simp⟩
  | succ k' ih =>
    have hL : S.boundary.length = 2 * k' + 6 := by
      have := hS.len_eq; have hc := congrArg List.length hcards; simp at hc; omega
    let S1 := rotateN (2 * k' + 5) S
    have hS1 : S1.Valid ht_pos := rotateN_valid ht_pos _ S hS
    have hL1 : S1.boundary.length = 2 * k' + 6 := by rw [rotateN_boundary_len ht_pos _ S hS, hL]
    have hcards1 : S1.openVerts.map Finset.card =
        2 :: 4 :: 2 :: (List.replicate k' 2 ++ [1, 2, 1] ++ List.replicate k' 2) := by
      rw [rotateN_openCards ht_pos _ S hS, hcards]
      have heq : [4] ++ List.replicate (k' + 1) 2 ++ [1, 2, 1] ++ List.replicate (k' + 1) 2 =
          (4 :: List.replicate (k' + 1) 2 ++ [1, 2, 1] ++ List.replicate k' 2) ++ [2] := by
        simp [List.replicate_succ', List.append_assoc]
      rw [heq, show 2 * k' + 5 = (4 :: List.replicate (k' + 1) 2 ++ [1, 2, 1] ++ List.replicate k' 2).length by
        simp; omega, List.rotate_append_length_eq]
      simp [List.replicate_succ, List.append_assoc]
    let S2 := foldZero S1
    have hS2 : S2.Valid ht_pos := foldZero_valid ht_pos S1 hS1 (by omega)
    have hsp2 := foldZero_spec ht_pos S1 hS1 (by omega)
    rcases openCards_eq_cons_implies hcards1 with ⟨v0, v1, v2, vr, hv0, hc0, hc1, hc2, hvr⟩
    have hfc := hsp2.2.2 v0 v1 v2 vr hv0
    have hcards2 : S2.openVerts.map Finset.card =
        [4] ++ List.replicate k' 2 ++ [1, 2, 1] ++ List.replicate k' 2 := by
      rw [hfc.1, hc0, hc2, hvr]; simp [List.append_assoc]
    rcases ih S2 hS2 hcards2 with ⟨S', hS', hu', hc', hcl'⟩
    refine ⟨S', hS', hu'.trans (by rw [hsp2.1, rotateN_usedFaces]), hc', ?_⟩
    rw [hcl', hfc.2, hc1, rotateN_closedVerts, List.replicate_succ', List.append_assoc]; simp

/-- Theorem 3B: Unconditional realizability of `(4^n) × (4^n)` for all `n ≥ 3`. -/
theorem realizes_reg4_4 {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → ℕ) (t : Fin n → ℕ)
    (hd4 : ∀ i, d i = 4) (ht4 : ∀ j, t j = 4) :
    ∃ M : FlagMap (2 * n), HasDegrees M d t := by
  have ht_pos : ∀ j, 0 < t j := fun j => by rw [ht4 j]; omega
  have ht_sum : (∑ j, t j) = 2 * (2 * n) := by simp [ht4]; ring
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; simp [j0, j1] at h
  let fs : List (Fin n) := ((Finset.univ.erase j0).erase j1).toList
  have hfs_nd : fs.Nodup := Finset.nodup_toList _
  have hfs_len : fs.length = n - 2 := by
    change ((Finset.univ.erase j0).erase j1).toList.length = n - 2
    rw [Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    omega
  let S0 := initState ht_pos j0
  have hS0 : S0.Valid ht_pos := initState_valid ht_pos j0
  have hsp0 := initState_spec ht_pos j0
  have hj1_u : j1 ∉ S0.usedFaces := by rw [hsp0.1]; simp [hj01.symm]
  have h1_ge2 : 2 ≤ t j1 := by rw [ht4 j1]; omega
  let S1 := attachFace j1 h1_ge2 S0
  have hS1 : S1.Valid ht_pos := attachFace_valid ht_pos j1 h1_ge2 S0 hS0 hj1_u (by rw [hsp0.2.1, ht4 j0]; omega)
  have hsp1 := attachFace_spec ht_pos j1 h1_ge2 S0 hS0 hj1_u (by rw [hsp0.2.1, ht4 j0]; omega)
  have hcards0 : S0.openVerts.map Finset.card = [1, 1, 1, 1] := by rw [hsp0.2.2.1, ht4 j0]; rfl
  rcases openCards_eq_cons_implies hcards0 with ⟨v0, v1, v2, vr, hv0, hc0, hc1, hc2, hvr⟩
  have hcards1 : S1.openVerts.map Finset.card = [2, 1, 1, 2, 1, 1] := by
    have := hsp1.2.2.2 v0 v1 (v2 :: vr) hv0
    rw [this, ht4 j1, hc0, hc1, List.map_cons, hc2, hvr]; rfl
  let S2 := rotateN 1 S1
  have hS2 : S2.Valid ht_pos := rotateN_valid ht_pos 1 S1 hS1
  have hcards2 : S2.openVerts.map Finset.card =
      [1, 1] ++ List.replicate 1 2 ++ [1, 1] ++ List.replicate 1 2 := by
    rw [rotateN_openCards ht_pos 1 S1 hS1, hcards1]; decide
  have hu2 : S2.usedFaces = {j0, j1} := by
    rw [rotateN_usedFaces, hsp1.1, hsp0.1]; ext x; simp [or_comm]
  have hdisj : ∀ j ∈ fs, j ∉ S2.usedFaces := by
    intro j hj; rw [hu2]; simp only [fs, Finset.mem_toList, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hj ⊢; push Not; exact ⟨hj.2.1, hj.1⟩
  rcases reg4_4_attach_loop ht_pos ht4 fs hfs_nd 1 S2 hS2 hdisj hcards2
    with ⟨S3, hS3, hu3, hcl3, hcards3⟩
  have hu3_univ : S3.usedFaces = Finset.univ := by
    ext j; simp only [Finset.mem_univ, iff_true, hu3, hu2, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, List.mem_toFinset, fs, Finset.mem_toList, Finset.mem_erase]
    by_cases h0 : j = j0
    · left; left; exact h0
    · by_cases h1 : j = j1
      · left; right; exact h1
      · right; exact ⟨h1, h0, trivial⟩
  have hcl3_nil : S3.closedVerts = [] := by rw [hcl3, rotateN_closedVerts, hsp1.2.2.1, hsp0.2.2.2]
  have hk_eq : 1 + fs.length = n - 1 := by omega
  rw [hk_eq] at hcards3
  let S4 := rotateN n S3
  have hS4 : S4.Valid ht_pos := rotateN_valid ht_pos n S3 hS3
  have hcards4 : S4.openVerts.map Finset.card =
      [2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 2) 2 := by
    rw [rotateN_openCards ht_pos n S3 hS3, hcards3]
    have hr : List.replicate (n - 1) 2 = List.replicate (n - 2) 2 ++ [2] := by
      rw [show n - 1 = (n - 2) + 1 by omega]; exact List.replicate_succ'
    let A : List ℕ := [1, 1] ++ List.replicate (n - 2) 2
    let B : List ℕ := [2, 1, 1] ++ List.replicate (n - 1) 2
    have hAB : [1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 1) 2 = A ++ B := by
      dsimp only [A, B]
      rw [hr]
      simp [List.append_assoc]
    have hlenA : A.length = n := by simp [A]; omega
    rw [hAB, ← hlenA, List.rotate_append_length_eq]
    simp [A, B, List.append_assoc]; omega
  have hL4 : S4.boundary.length = 2 * n + 2 := by
    have := hS4.len_eq; have hc := congrArg List.length hcards4; simp at hc; omega
  let S5 := crossNonAdj n S4
  have hS5 : S5.Valid ht_pos := crossNonAdj_valid ht_pos n S4 hS4 (by omega) (by omega)
  have hsp5 := crossNonAdj_spec ht_pos n S4 hS4 (by omega) (by omega)
  have hget : ∀ i (hi : i < S4.openVerts.length),
      (S4.openVerts[i]'hi).card = ([2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 2) 2)[i]'(by
        have hc := congrArg List.length hcards4; simp at hc ⊢; omega) := fun i hi => by
    have := congrArg (fun l => l[i]?) hcards4
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by have hc := congrArg List.length hcards4; simp at hc ⊢; omega)] at this
    exact Option.some.inj this
  have hcards5 : S5.openVerts.map Finset.card =
      [4] ++ List.replicate (n - 2) 2 ++ [1, 2, 1] ++ List.replicate (n - 2) 2 := by
    rw [hsp5.2.2.2]
    have h0 : (S4.openVerts[0]'(by have := hS4.len_eq; omega)).card = 2 := by rw [hget]; simp
    have h1 : (S4.openVerts[1]'(by have := hS4.len_eq; omega)).card = 1 := by rw [hget]; simp
    have hj : (S4.openVerts[n + 1]'(by have := hS4.len_eq; omega)).card = 2 := by
      rw [hget]
      have hidx : ([2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 2) 2)[n + 1]? = some 2 := by
        have hlen3 : ([2, 1, 1] : List ℕ).length = 3 := rfl
        rw [show [2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 2) 2 =
            [2, 1, 1] ++ (List.replicate (n - 1) 2 ++ ([1, 1] ++ List.replicate (n - 2) 2)) by simp [List.append_assoc]]
        rw [List.getElem?_append_right (by rw [hlen3]; omega), hlen3,
            List.getElem?_append_left (by simp; omega)]
        rw [List.getElem?_replicate, if_pos (by omega)]
      rw [List.getElem?_eq_getElem (by simp; omega)] at hidx; exact Option.some.inj hidx
    have hj1 : (S4.openVerts[n + 2]'(by have := hS4.len_eq; omega)).card = 1 := by
      rw [hget]
      have hidx : ([2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 2) 2)[n + 2]? = some 1 := by
        have hlen3 : ([2, 1, 1] : List ℕ).length = 3 := rfl
        rw [show [2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 2) 2 =
            [2, 1, 1] ++ (List.replicate (n - 1) 2 ++ ([1, 1] ++ List.replicate (n - 2) 2)) by simp [List.append_assoc]]
        rw [List.getElem?_append_right (by rw [hlen3]; omega), hlen3,
            List.getElem?_append_right (by simp)]
        have hz : n + 2 - 3 - (List.replicate (n - 1) 2).length = 0 := by simp
        rw [hz]; rfl
      rw [List.getElem?_eq_getElem (by simp; omega)] at hidx; exact Option.some.inj hidx
    have hov1 : ((S4.openVerts.drop 2).take (n - 1)).map Finset.card =
        [1] ++ List.replicate (n - 2) 2 := by
      rw [List.map_take, List.map_drop, hcards4]
      let P1 : List ℕ := [2, 1]
      have hlenP1 : P1.length = 2 := rfl
      rw [show [2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 2) 2 =
          P1 ++ (([1] ++ List.replicate (n - 2) 2) ++ ([2, 1, 1] ++ List.replicate (n - 2) 2)) by
        have hr : List.replicate (n - 1) 2 = List.replicate (n - 2) 2 ++ [2] := by
          rw [show n - 1 = (n - 2) + 1 by omega]; exact List.replicate_succ'
        simp [P1, hr, List.append_assoc]]
      rw [← hlenP1, List.drop_left]
      rw [List.take_left' (by simp; omega)]
    have hov2 : (S4.openVerts.drop (n + 3)).map Finset.card =
        [1] ++ List.replicate (n - 2) 2 := by
      rw [List.map_drop, hcards4]
      let P : List ℕ := [2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1]
      have hlenP : P.length = n + 3 := by simp [P]; omega
      rw [show [2, 1, 1] ++ List.replicate (n - 1) 2 ++ [1, 1] ++ List.replicate (n - 2) 2 =
          P ++ ([1] ++ List.replicate (n - 2) 2) by simp [P, List.append_assoc]]
      rw [← hlenP, List.drop_left]
    rw [h0, h1, hj, hj1, hov1, hov2]
    simp [List.reverse_replicate, List.append_assoc]
  rcases reg4_4_fold_loop ht_pos (n - 2) S5 hS5 hcards5 with ⟨S6, hS6, hu6, hcards6, hcl6⟩
  have hL6 : S6.boundary.length = 4 := by
    have := hS6.len_eq; have hc := congrArg List.length hcards6; simp at hc; omega
  let S7 := rotateN 3 S6
  have hS7 : S7.Valid ht_pos := rotateN_valid ht_pos 3 S6 hS6
  have hcards7 : S7.openVerts.map Finset.card = [1, 4, 1, 2] := by
    rw [rotateN_openCards ht_pos 3 S6 hS6, hcards6]; decide
  have hL7 : S7.boundary.length = 4 := by rw [rotateN_boundary_len ht_pos 3 S6 hS6, hL6]
  let S8 := foldZero S7
  have hS8 : S8.Valid ht_pos := foldZero_valid ht_pos S7 hS7 (by omega)
  have hsp8 := foldZero_spec ht_pos S7 hS7 (by omega)
  rcases openCards_eq_cons_implies hcards7 with ⟨a0, a1, a2, ar, ha0, ha0c, ha1c, ha2c, har⟩
  have hfc8 := hsp8.2.2 a0 a1 a2 ar ha0
  have hcl8 : S8.closedVerts.map Finset.card = List.replicate (n - 1) 4 := by
    rw [hfc8.2, ha1c, rotateN_closedVerts, hcl6, hsp5.2.2.1, rotateN_closedVerts, hcl3_nil]
    simp [show n - 1 = (n - 2) + 1 by omega, List.replicate_succ]
  have hL8 : S8.boundary.length = 2 := by rw [hsp8.2.1, hL7]
  let S9 := closeTwisted S8
  have hS9 : S9.Valid ht_pos := closeTwisted_valid ht_pos S8 hS8 hL8
  have hsp9 := closeTwisted_spec ht_pos S8 hS8 hL8
  have hu8_univ : S8.usedFaces = Finset.univ := by
    rw [hsp8.1, rotateN_usedFaces, hu6, hsp5.1, rotateN_usedFaces, hu3_univ]
  have hcl9_tail : ∃ v, S9.closedVerts = v :: S8.closedVerts := by
    rcases hb : S8.boundary with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp_all
    rcases hv : S8.openVerts with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
    · have := hS8.len_eq; rw [hb, hv] at this; simp at this
    · have := hS8.len_eq; rw [hb, hv] at this; simp at this
    · exact ⟨u0 ∪ u1, by dsimp [S9, closeTwisted]; rw [hb, hv]⟩
    · have := hS8.len_eq; rw [hb, hv] at this; simp at this
  rcases hcl9_tail with ⟨v, hv⟩
  have hsum9 := OnlineState.sum_cards_eq ht_pos S9 hS9
  rw [hsp9.1, hu8_univ, ht_sum, hsp9.2.2.1, hv, List.map_cons, List.sum_cons, hcl8] at hsum9
  simp only [List.sum_replicate, smul_eq_mul, List.map_nil, List.sum_nil, add_zero] at hsum9
  have hv4 : v.card = 4 := by omega
  have hperm : (S9.closedVerts.map Finset.card).Perm (List.ofFn d) := by
    rw [hv, List.map_cons, hcl8, hv4, show 4 :: List.replicate (n - 1) 4 = List.replicate n 4 by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, List.replicate_succ]]
    rw [show List.ofFn d = List.replicate n 4 by
      apply List.ext_getElem <;> simp [hd4]]
  exact OnlineState.toFlagMap_perm ht_pos ht_sum S9 hS9 hsp9.2.1 (hsp9.1.trans hu8_univ) hperm

/-! ### 11. Theorem 2: High-Max regime (`d_max ≥ m + 2g + 4` and `t_max ≥ n + 1`) + dual -/

private lemma high_max_pump_pos {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (ht3 : ∀ j, 3 ≤ t j)
    (k : ℕ) (hk_pos : 0 < k) (fs : List (Fin m)) (hnd : fs.Nodup) (hk : k ≤ fs.length)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hdisj : ∀ j ∈ fs, j ∉ S.usedFaces)
    (a : ℕ) (mid tail : List ℕ) (hmid : mid ≠ [])
    (hcards : S.openVerts.map Finset.card = a :: (mid ++ tail)) :
    ∃ (S' : OnlineState t) (mt : List ℕ),
      S'.Valid ht_pos ∧
      S'.usedFaces = S.usedFaces ∪ (fs.take k).toFinset ∧
      S'.closedVerts = S.closedVerts ∧
      mt ≠ [] ∧
      S'.openVerts.map Finset.card = (a + k) :: (1 :: mt ++ tail) ∧
      S'.boundary.length % 2 = (S.boundary.length + (∑ j ∈ (fs.take k).toFinset, t j)) % 2 := by
  induction k generalizing fs S a mid with
  | zero => omega
  | succ k' ih =>
    match fs with
    | [] => simp at hk
    | j :: rest =>
      rw [List.nodup_cons] at hnd
      have hj3 : 3 ≤ t j := ht3 j
      have hj2 : 2 ≤ t j := by omega
      match mid with
      | [] => exact absurd rfl hmid
      | b :: ms =>
        have hL : 2 ≤ S.boundary.length := by
          have := hS.len_eq; have hc := congrArg List.length hcards; simp at hc; omega
        let S1 := attachFace j hj2 S
        have hS1 : S1.Valid ht_pos := attachFace_valid ht_pos j hj2 S hS (hdisj j (by simp)) (by omega)
        have hsp1 := attachFace_spec ht_pos j hj2 S hS (hdisj j (by simp)) hL
        rcases openCards_eq_two_implies (by simpa [List.cons_append] using hcards :
            S.openVerts.map Finset.card = a :: b :: (ms ++ tail))
          with ⟨v0, v1, vr, hv0, hc0, hc1, hvr⟩
        let mt1 : List ℕ := List.replicate (t j - 3) 1 ++ (b + 1) :: ms
        have hmt1_ne : mt1 ≠ [] := by simp [mt1]
        have hcards1 : S1.openVerts.map Finset.card = (a + 1) :: (1 :: mt1 ++ tail) := by
          have := hsp1.2.2.2 v0 v1 vr hv0
          rw [this, hc0, hc1, hvr]
          rw [show t j - 2 = (t j - 3) + 1 by omega, List.replicate_succ]
          simp [mt1, List.append_assoc]
        have hpar1 : S1.boundary.length % 2 = (S.boundary.length + t j) % 2 := by
          rw [hsp1.2.1]; omega
        cases k' with
        | zero =>
          exact ⟨S1, mt1, hS1, by rw [hsp1.1]; simp [List.take_succ_cons], hsp1.2.2.1, hmt1_ne, hcards1,
            by simpa [List.take_succ_cons] using hpar1⟩
        | succ k'' =>
          have hdisj' : ∀ j' ∈ rest, j' ∉ S1.usedFaces := by
            intro j' hj'; rw [hsp1.1, Finset.mem_insert]; push Not
            exact ⟨fun h => hnd.1 (h ▸ hj'), hdisj j' (by simp [hj'])⟩
          rcases ih (by omega) rest hnd.2 (by simp at hk; omega) S1 hS1 hdisj'
            (a + 1) (1 :: mt1) (by simp) hcards1
            with ⟨S', mt', hS', hu', hcl', hmt'_ne, hcards', hpar'⟩
          have hj_notin_take : j ∉ (rest.take (k'' + 1)).toFinset := by
            rw [List.mem_toFinset]; exact fun h => hnd.1 (List.mem_of_mem_take h)
          refine ⟨S', mt', hS', ?_, hcl'.trans hsp1.2.2.1, hmt'_ne, ?_, ?_⟩
          · rw [hu', hsp1.1, List.take_succ_cons, List.toFinset_cons]
            ext x; simp [or_left_comm, or_comm, or_assoc]
          · simpa [Nat.add_assoc, Nat.add_comm] using hcards'
          · rw [hpar', List.take_succ_cons, List.toFinset_cons, Finset.sum_insert hj_notin_take]
            have hstep : (S1.boundary.length + ∑ x ∈ (rest.take (k'' + 1)).toFinset, t x) % 2 =
                ((S.boundary.length + t j) + ∑ x ∈ (rest.take (k'' + 1)).toFinset, t x) % 2 := by
              rw [Nat.add_mod, hpar1, ← Nat.add_mod]
            rw [hstep]; congr 1; omega

private lemma high_max_loop {m : ℕ} {t : Fin m → ℕ} (ht_pos : ∀ j, 0 < t j)
    (ht3 : ∀ j, 3 ≤ t j)
    (ds : List ℕ) (hds_ne : ds ≠ []) (hds3 : ∀ x ∈ ds, 3 ≤ x)
    (fs : List (Fin m)) (hnd : fs.Nodup)
    (a : ℕ) (ha : a = 1 ∨ a = 2)
    (hfuel : (ds.map (fun x => x - 2)).sum + (a % 2) ≤ fs.length)
    (S : OnlineState t) (hS : S.Valid ht_pos)
    (hdisj : ∀ j ∈ fs, j ∉ S.usedFaces)
    (mid : List ℕ) (hmid : mid ≠ [])
    (hparS : S.boundary.length % 2 = (∑ j ∈ S.usedFaces, t j) % 2)
    (hcards : S.openVerts.map Finset.card = a :: (mid ++ List.replicate ds.length 1)) :
    ∃ (S' : OnlineState t) (mid' : List ℕ),
      S'.Valid ht_pos ∧
      S.usedFaces ⊆ S'.usedFaces ∧
      (∀ j, j ∈ S'.usedFaces → j ∈ S.usedFaces ∨ j ∈ fs) ∧
      mid' ≠ [] ∧
      S'.openVerts.map Finset.card = 2 :: mid' ∧
      S'.closedVerts.map Finset.card = ds.reverse ++ S.closedVerts.map Finset.card ∧
      S'.boundary.length % 2 = (∑ j ∈ S'.usedFaces, t j) % 2 := by
  induction ds generalizing fs a S mid with
  | nil => exact absurd rfl hds_ne
  | cons x ds' ih =>
    have hx3 : 3 ≤ x := hds3 x (by simp)
    let need := x - a
    have hneed_pos : 0 < need := by rcases ha with rfl | rfl <;> omega
    have hneed_eq : need = (x - 2) + (a % 2) := by rcases ha with rfl | rfl <;> omega
    have hneed_le : need ≤ fs.length := by simp at hfuel; omega
    rcases high_max_pump_pos ht_pos ht3 need hneed_pos fs hnd hneed_le S hS hdisj
      a mid (List.replicate (ds'.length + 1) 1) hmid (by simpa using hcards)
      with ⟨S1, mt, hS1, hu1, hcl1, hmt_ne, hcards1, hpar1⟩
    have hax : a + need = x := by omega
    rw [hax] at hcards1
    have hL1 : S1.boundary.length = mt.length + ds'.length + 3 := by
      have := hS1.len_eq; have hc := congrArg List.length hcards1; simp at hc; omega
    let S2 := rotateN (S1.boundary.length - 1) S1
    have hS2 : S2.Valid ht_pos := rotateN_valid ht_pos _ S1 hS1
    have hL2 : S2.boundary.length = S1.boundary.length := rotateN_boundary_len ht_pos _ S1 hS1
    have hcards2 : S2.openVerts.map Finset.card =
        1 :: x :: 1 :: (mt ++ List.replicate ds'.length 1) := by
      rw [rotateN_openCards ht_pos _ S1 hS1, hcards1]
      have hrep : List.replicate (ds'.length + 1) 1 = List.replicate ds'.length 1 ++ [1] :=
        List.replicate_succ'
      have heq : x :: (1 :: mt ++ List.replicate (ds'.length + 1) 1) =
          (x :: 1 :: (mt ++ List.replicate ds'.length 1)) ++ [1] := by
        rw [hrep]; simp [List.append_assoc]
      rw [heq, show S1.boundary.length - 1 = (x :: 1 :: (mt ++ List.replicate ds'.length 1)).length by
        simp; omega, List.rotate_append_length_eq]
      simp [List.append_assoc]
    let S3 := foldZero S2
    have hS3 : S3.Valid ht_pos := foldZero_valid ht_pos S2 hS2 (by omega)
    have hsp3 := foldZero_spec ht_pos S2 hS2 (by omega)
    rcases openCards_eq_cons_implies hcards2 with ⟨v0, v1, v2, vr, hv0, hc0, hc1, hc2, hvr⟩
    have hfc := hsp3.2.2 v0 v1 v2 vr hv0
    have hcards3 : S3.openVerts.map Finset.card = 2 :: (mt ++ List.replicate ds'.length 1) := by
      rw [hfc.1, hc0, hc2, hvr]
    have hcl3 : S3.closedVerts.map Finset.card = x :: S.closedVerts.map Finset.card := by
      rw [hfc.2, hc1, rotateN_closedVerts, hcl1]
    have hu3 : S3.usedFaces = S.usedFaces ∪ (fs.take need).toFinset := by
      rw [hsp3.1, rotateN_usedFaces, hu1]
    have hpar3 : S3.boundary.length % 2 = (∑ j ∈ S3.usedFaces, t j) % 2 := by
      have hd_ut : Disjoint S.usedFaces (fs.take need).toFinset :=
        Finset.disjoint_right.mpr (fun j hj => hdisj j (List.mem_of_mem_take (List.mem_toFinset.mp hj)))
      rw [hsp3.2.1, hL2, hu3, Finset.sum_union hd_ut]
      omega
    let fs' := fs.drop need
    have hnd' : fs'.Nodup := (List.take_append_drop need fs ▸ hnd |> List.nodup_append.mp).2.1
    have hdisj' : ∀ j ∈ fs', j ∉ S3.usedFaces := by
      intro j hj; rw [hu3, Finset.mem_union, List.mem_toFinset]; push Not
      refine ⟨hdisj j (List.mem_of_mem_drop hj), fun ht => ?_⟩
      have hdisj_td := (List.take_append_drop need fs ▸ hnd |> List.nodup_append.mp).2.2
      exact hdisj_td j ht j hj rfl
    have hfuel' : (ds'.map (fun y => y - 2)).sum + (2 % 2) ≤ fs'.length := by
      simp only [List.length_drop, fs']; simp at hfuel; omega
    cases hds' : ds' with
    | nil =>
      refine ⟨S3, mt, hS3, ?_, ?_, hmt_ne, by simpa [hds'] using hcards3, by simp [hcl3], hpar3⟩
      · rw [hu3]; exact Finset.subset_union_left
      · intro j hj; rw [hu3, Finset.mem_union, List.mem_toFinset] at hj
        exact hj.elim Or.inl (fun h => Or.inr (List.mem_of_mem_take h))
    | cons y ys =>
      subst hds'
      rcases ih (by simp) (fun z hz => hds3 z (by simp [hz])) fs' hnd' 2 (Or.inr rfl) hfuel' S3 hS3 hdisj'
        mt hmt_ne hpar3 hcards3 with ⟨S', mid', hS', hsub', honly', hmid'_ne, hc', hcl', hpar'⟩
      refine ⟨S', mid', hS', ?_, ?_, hmid'_ne, hc', ?_, hpar'⟩
      · exact Finset.Subset.trans (by rw [hu3]; exact Finset.subset_union_left) hsub'
      · intro j hj
        rcases honly' j hj with h3 | hf'
        · rw [hu3, Finset.mem_union, List.mem_toFinset] at h3
          exact h3.elim Or.inl (fun h => Or.inr (List.mem_of_mem_take h))
        · exact Or.inr (List.mem_of_mem_drop hf')
      · rw [hcl', hcl3]; simp [List.reverse_cons, List.append_assoc]

/-- Theorem 2: Unconditional realizability in the High-Max regime
    (`n, m ≥ 3`, `d_i, t_j ≥ 3`, `d_max ≥ m + 2*(e - n - m) + 4`, `t_max ≥ n + 1`). -/
theorem realizes_high_max {e n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hd3 : ∀ i, 3 ≤ d i) (ht3 : ∀ j, 3 ≤ t j)
    (hd_sum : (∑ i, d i) = 2 * e) (ht_sum : (∑ j, t j) = 2 * e)
    (he : n + m ≤ e)
    (i_max : Fin n) (hd_max : m + 2 * (e - n - m) + 4 ≤ d i_max)
    (j_max : Fin m) (ht_max : n + 1 ≤ t j_max) :
    ∃ M : FlagMap e, HasDegrees M d t := by
  have ht_pos : ∀ j, 0 < t j := fun j => by have := ht3 j; omega
  let d_list : List (Fin n) := (Finset.univ.erase i_max).toList
  let ds : List ℕ := d_list.map d
  have hds_len : ds.length = n - 1 := by
    simp [ds, d_list, Finset.card_erase_of_mem (Finset.mem_univ i_max), Finset.card_univ, Fintype.card_fin]
  have hds3 : ∀ x ∈ ds, 3 ≤ x := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact hd3 i
  have hds_sum : ds.sum + d i_max = 2 * e := by
    have hnd : d_list.Nodup := Finset.nodup_toList _
    have htot := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i_max)
    rw [hd_sum] at htot
    have hs : ds.sum = ∑ i ∈ Finset.univ.erase i_max, d i := by
      simp [ds, ← List.sum_toFinset d hnd, d_list]
    omega
  have hds_sub2_sum : (ds.map (fun x => x - 2)).sum + 2 * ds.length = ds.sum := by
    have haux : ∀ (l : List ℕ), (∀ x ∈ l, 3 ≤ x) → (l.map (fun x => x - 2)).sum + 2 * l.length = l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl
        have hx : 2 ≤ x := by have := hl x (by simp); omega
        have ih' := ih (fun y hy => hl y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact haux ds hds3
  let fs : List (Fin m) := (Finset.univ.erase j_max).toList
  have hfs_nd : fs.Nodup := Finset.nodup_toList _
  have hfs_len : fs.length = m - 1 := by
    simp [fs, Finset.card_erase_of_mem (Finset.mem_univ j_max), Finset.card_univ, Fintype.card_fin]
  have hfuel : (ds.map (fun x => x - 2)).sum + (1 % 2) ≤ fs.length := by omega
  let S0 := initState ht_pos j_max
  have hS0 : S0.Valid ht_pos := initState_valid ht_pos j_max
  have hsp0 := initState_spec ht_pos j_max
  have hdisj0 : ∀ j ∈ fs, j ∉ S0.usedFaces := by
    intro j hj; rw [hsp0.1, Finset.mem_singleton]
    have := Finset.mem_toList.mp hj; exact (Finset.mem_erase.mp this).1
  let mid0 : List ℕ := List.replicate (t j_max - ds.length - 1) 1
  have hmid0_ne : mid0 ≠ [] := by simp [mid0]; omega
  have hcards0 : S0.openVerts.map Finset.card = 1 :: (mid0 ++ List.replicate ds.length 1) := by
    rw [hsp0.2.2.1]
    have ht_eq : t j_max = 1 + (t j_max - ds.length - 1) + ds.length := by omega
    conv_lhs => rw [ht_eq]
    rw [show 1 + (t j_max - ds.length - 1) + ds.length =
          ((t j_max - ds.length - 1) + ds.length) + 1 by omega,
        List.replicate_succ, List.replicate_add]
  have hpar0 : S0.boundary.length % 2 = (∑ j ∈ S0.usedFaces, t j) % 2 := by
    rw [hsp0.1, hsp0.2.1]; simp
  rcases high_max_loop ht_pos ht3 ds (by intro h; have := congrArg List.length h; simp [hds_len] at this; omega) hds3 fs hfs_nd 1 (Or.inl rfl) hfuel S0 hS0 hdisj0
    mid0 hmid0_ne hpar0 hcards0 with ⟨S1, mid1, hS1, _, _, hmid1_ne, hcards1, hcl1, hpar1⟩
  let fs_rem : List (Fin m) := (Finset.univ \ S1.usedFaces).toList
  have hrem_nd : fs_rem.Nodup := Finset.nodup_toList _
  have hrem_ge2 : ∀ j ∈ fs_rem, 2 ≤ t j := fun j _ => by have := ht3 j; omega
  have hrem_disj : ∀ j ∈ fs_rem, j ∉ S1.usedFaces := fun j hj => by
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2
  have hL1 : 2 ≤ S1.boundary.length := by
    have := hS1.len_eq; have hc := congrArg List.length hcards1
    cases mid1 with
    | nil => exact absurd rfl hmid1_ne
    | cons _ _ => simp at hc; omega
  have attach_rem : ∀ (ls : List (Fin m)) (T : OnlineState t),
      ls.Nodup → (∀ j ∈ ls, 2 ≤ t j) → T.Valid ht_pos →
      (∀ j ∈ ls, j ∉ T.usedFaces) → 2 ≤ T.boundary.length →
      T.boundary.length % 2 = (∑ j ∈ T.usedFaces, t j) % 2 →
      ∃ T' : OnlineState t, T'.Valid ht_pos ∧
        T'.usedFaces = T.usedFaces ∪ ls.toFinset ∧
        T'.closedVerts = T.closedVerts ∧
        2 ≤ T'.boundary.length ∧
        T'.boundary.length % 2 = (∑ j ∈ T'.usedFaces, t j) % 2 := by
    intro ls
    induction ls with
    | nil => intro T _ _ hT _ hL hparT; exact ⟨T, hT, by simp, rfl, hL, hparT⟩
    | cons j rest ihT =>
      intro T hnd hg2 hT hdj hL hparT
      rw [List.nodup_cons] at hnd
      have hj2 : 2 ≤ t j := hg2 j (by simp)
      let T1 := attachFace j hj2 T
      have hT1 : T1.Valid ht_pos := attachFace_valid ht_pos j hj2 T hT (hdj j (by simp)) (by omega)
      have hspT := attachFace_spec ht_pos j hj2 T hT (hdj j (by simp)) hL
      have hparT1 : T1.boundary.length % 2 = (∑ j' ∈ T1.usedFaces, t j') % 2 := by
        rw [hspT.1, Finset.sum_insert (hdj j (by simp)), hspT.2.1]; omega
      have hdj' : ∀ j' ∈ rest, j' ∉ T1.usedFaces := by
        intro j' hj'; rw [hspT.1, Finset.mem_insert]; push Not
        exact ⟨fun h => hnd.1 (h ▸ hj'), hdj j' (by simp [hj'])⟩
      rcases ihT T1 hnd.2 (fun j' hj' => hg2 j' (by simp [hj'])) hT1 hdj'
        (by rw [hspT.2.1]; omega) hparT1 with ⟨T', hT', hu', hcl', hL', hpar'⟩
      exact ⟨T', hT', by rw [hu', hspT.1]; ext x; simp [or_left_comm, or_comm, or_assoc],
             hcl'.trans hspT.2.2.1, hL', hpar'⟩
  rcases attach_rem fs_rem S1 hrem_nd hrem_ge2 hS1 hrem_disj hL1 hpar1
    with ⟨S2, hS2, hu2, hcl2, hL2, hpar2⟩
  have hu2_univ : S2.usedFaces = Finset.univ := by
    ext j; simp only [Finset.mem_univ, iff_true, hu2, Finset.mem_union, List.mem_toFinset,
      fs_rem, Finset.mem_toList, Finset.mem_sdiff, true_and]
    exact em (j ∈ S1.usedFaces)
  have hL2_even : S2.boundary.length % 2 = 0 := by
    rw [hpar2, hu2_univ, ht_sum]; omega
  let k_cross := (S2.boundary.length - 2) / 2
  have hL2_eq : S2.boundary.length = 2 + 2 * k_cross := by omega
  rcases cross_to_two ht_pos k_cross S2 hS2 hL2_eq with ⟨S3, hS3, hu3, hL3, hcl3⟩
  let S4 := closeTwisted S3
  have hS4 : S4.Valid ht_pos := closeTwisted_valid ht_pos S3 hS3 hL3
  have hsp4 := closeTwisted_spec ht_pos S3 hS3 hL3
  have hcl4_tail : ∃ v, S4.closedVerts = v :: S3.closedVerts := by
    rcases hb : S3.boundary with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
    · rw [hb] at hL3; simp at hL3
    · rw [hb] at hL3; simp at hL3
    · rcases hv : S3.openVerts with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
      · have := hS3.len_eq; rw [hb, hv] at this; simp at this
      · have := hS3.len_eq; rw [hb, hv] at this; simp at this
      · exact ⟨u0 ∪ u1, by dsimp [S4, closeTwisted]; rw [hb, hv]⟩
      · have := hS3.len_eq; rw [hb, hv] at this; simp at this
    · rw [hb] at hL3; simp at hL3
  rcases hcl4_tail with ⟨v, hv⟩
  have hcl3_cards : S3.closedVerts.map Finset.card = ds.reverse ++ [] := by
    rw [hcl3, hcl2, hcl1, hsp0.2.2.2]; rfl
  have hsum4 := OnlineState.sum_cards_eq ht_pos S4 hS4
  rw [hsp4.1, hu3, hu2_univ, ht_sum, hsp4.2.2.1, hv, List.map_cons, List.sum_cons, hcl3_cards] at hsum4
  simp only [List.append_nil, List.sum_reverse, List.map_nil, List.sum_nil, add_zero] at hsum4
  have hv_card : v.card = d i_max := by omega
  have hperm : (S4.closedVerts.map Finset.card).Perm (List.ofFn d) := by
    rw [hv, List.map_cons, hcl3_cards, hv_card, List.append_nil]
    have hp1 : (d i_max :: ds.reverse).Perm (d i_max :: ds) :=
      List.Perm.cons _ (List.reverse_perm ds)
    have hp_idx : (i_max :: d_list).Perm (List.finRange n) := by
      have hnd1 : (i_max :: d_list).Nodup :=
        List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl,
          Finset.nodup_toList _⟩
      have hnd2 : (List.finRange n).Nodup := List.nodup_finRange n
      exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun i => by
        simp only [List.mem_cons, d_list, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ,
          and_true, List.mem_finRange, iff_true]
        exact em (i = i_max))
    have hp2 : (d i_max :: ds).Perm (List.ofFn d) := by
      have := hp_idx.map d
      simpa [ds, List.ofFn_eq_map] using this
    exact hp1.trans hp2
  exact OnlineState.toFlagMap_perm ht_pos ht_sum S4 hS4 hsp4.2.1 (hsp4.1.trans (hu3.trans hu2_univ)) hperm

/-- Dual of Theorem 2: High-Max on face degrees (`t_max ≥ n + 2*(e - n - m) + 4` and `d_max ≥ m + 1`). -/
theorem realizes_high_max_dual {e n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hd3 : ∀ i, 3 ≤ d i) (ht3 : ∀ j, 3 ≤ t j)
    (hd_sum : (∑ i, d i) = 2 * e) (ht_sum : (∑ j, t j) = 2 * e)
    (he : n + m ≤ e)
    (j_max : Fin m) (ht_max : n + 2 * (e - n - m) + 4 ≤ t j_max)
    (i_max : Fin n) (hd_max : m + 1 ≤ d i_max) :
    ∃ M : FlagMap e, HasDegrees M d t :=
  exists_dual (realizes_high_max hm hn t d ht3 hd3 ht_sum hd_sum (by omega) j_max (by omega) i_max hd_max)


end OnlineKit

end Arxiv200800573C2R2H1

theorem OMA.solution : OMA.R_arxiv_2008_00573_c2_R2.H1 := by
  intro e n m hn hm d t hd ht hsd hst hnm hcase
  rcases hcase with rfl | rfl | ⟨hn3, rfl, hd6, ht3⟩ | ⟨hm3, rfl, hd3, ht6⟩ |
    ⟨hn3, rfl, hd4, ht4⟩ | ⟨hn3, hm3, hd3, ht3, ⟨i_max, hdm⟩, ⟨j_max, htm⟩⟩ |
    ⟨hn3, hm3, hd3, ht3, ⟨j_max, htm⟩, ⟨i_max, hdm⟩⟩
  · exact Arxiv200800573C2R2H1.OnlineKit.realizes_n1 hm d t ht hsd hst hnm
  · exact Arxiv200800573C2R2H1.OnlineKit.realizes_m1 hn d t hd hsd hst hnm
  · have he : e = 3 * n := by
      have : (∑ i : Fin n, d i) = 6 * n := by simp [hd6]; ring
      omega
    subst he
    exact Arxiv200800573C2R2H1.OnlineKit.realizes_reg6_3 hn3 d t hd6 ht3
  · have he : e = 3 * m := by
      have : (∑ j : Fin m, t j) = 6 * m := by simp [ht6]; ring
      omega
    subst he
    exact Arxiv200800573C2R2H1.OnlineKit.realizes_reg3_6 hm3 d t hd3 ht6
  · have he : e = 2 * m := by
      have : (∑ i : Fin m, d i) = 4 * m := by simp [hd4]; ring
      omega
    subst he
    exact Arxiv200800573C2R2H1.OnlineKit.realizes_reg4_4 hn3 d t hd4 ht4
  · exact Arxiv200800573C2R2H1.OnlineKit.realizes_high_max hn3 hm3 d t hd3 ht3 hsd hst hnm i_max hdm j_max htm
  · exact Arxiv200800573C2R2H1.OnlineKit.realizes_high_max_dual hn3 hm3 d t hd3 ht3 hsd hst hnm j_max htm i_max hdm
