import OMAReductions.R_oeis_a351413_c2_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm
/-!
Proof of `oeis-a351413-c2.R1.H3.R1.H1` (`∀ I : Instance 4, numStable I ≤ 10`).
By Conway's join theorem for stable matchings, for any two stable matchings `μ, ν` of `I`,
the man-preferred join `m ↦ min_{I.1 m}(μ m, ν m)` is injective on `Fin 4`.
Relabeling women so `I.1 0 = id` and men `{1, 2, 3}` so `I.1 1 ≤ I.1 2 ≤ I.1 3` reduces to
2,600 sorted men's preference profiles. For every one of these 2,600 profiles, greedy
coloring of the 24-vertex join-compatibility graph uses at most 10 colors (verified in the
kernel), yielding an injection from `{μ // IsStable I μ}` into `Fin 10`.
-/

namespace OMA.P_oeis_a351413_c2_R1_H3_R1_H1

open OMA.S_oeis_a351413_c2

private structure P4 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

private def applyP4 (p : P4) : ℕ → ℕ
  | 0 => p.a
  | 1 => p.b
  | 2 => p.c
  | _ => p.d

private def permToP4 (μ : Equiv.Perm (Fin 4)) : P4 :=
  ⟨(μ 0).val, (μ 1).val, (μ 2).val, (μ 3).val⟩

private lemma applyP4_permToP4 (μ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    applyP4 (permToP4 μ) i.val = (μ i).val := by
  fin_cases i <;> rfl

private lemma permToP4_injective : Function.Injective permToP4 := by
  intro μ ν h
  ext i
  have h0 := congrArg (fun p => applyP4 p i.val) h
  simpa [applyP4_permToP4] using h0

private def allP4 : List P4 :=
  [ ⟨0, 1, 2, 3⟩, ⟨0, 1, 3, 2⟩, ⟨0, 2, 1, 3⟩, ⟨0, 2, 3, 1⟩, ⟨0, 3, 1, 2⟩, ⟨0, 3, 2, 1⟩,
    ⟨1, 0, 2, 3⟩, ⟨1, 0, 3, 2⟩, ⟨1, 2, 0, 3⟩, ⟨1, 2, 3, 0⟩, ⟨1, 3, 0, 2⟩, ⟨1, 3, 2, 0⟩,
    ⟨2, 0, 1, 3⟩, ⟨2, 0, 3, 1⟩, ⟨2, 1, 0, 3⟩, ⟨2, 1, 3, 0⟩, ⟨2, 3, 0, 1⟩, ⟨2, 3, 1, 0⟩,
    ⟨3, 0, 1, 2⟩, ⟨3, 0, 2, 1⟩, ⟨3, 1, 0, 2⟩, ⟨3, 1, 2, 0⟩, ⟨3, 2, 0, 1⟩, ⟨3, 2, 1, 0⟩ ]

private lemma permToP4_mem_allP4 (μ : Equiv.Perm (Fin 4)) : permToP4 μ ∈ allP4 := by
  have h : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (⟨a.val, b.val, c.val, d.val⟩ : P4) ∈ allP4 := by decide
  exact h (μ 0) (μ 1) (μ 2) (μ 3)
    (fun heq => absurd (μ.injective heq) (by decide))
    (fun heq => absurd (μ.injective heq) (by decide))
    (fun heq => absurd (μ.injective heq) (by decide))
    (fun heq => absurd (μ.injective heq) (by decide))
    (fun heq => absurd (μ.injective heq) (by decide))
    (fun heq => absurd (μ.injective heq) (by decide))

private def joinCompat (r1 r2 r3 x y : P4) : Bool :=
  let w0 := if Nat.ble x.a y.a then x.a else y.a
  let w1 := if Nat.ble (applyP4 r1 x.b) (applyP4 r1 y.b) then x.b else y.b
  if Nat.beq w0 w1 then false else
  let w2 := if Nat.ble (applyP4 r2 x.c) (applyP4 r2 y.c) then x.c else y.c
  if Nat.beq w0 w2 || Nat.beq w1 w2 then false else
  let w3 := if Nat.ble (applyP4 r3 x.d) (applyP4 r3 y.d) then x.d else y.d
  !(Nat.beq w0 w3 || Nat.beq w1 w3 || Nat.beq w2 w3)

private lemma join_injective_of_stable {I : Instance 4} {μ ν : Equiv.Perm (Fin 4)}
    (hμ : IsStable I μ) (hν : IsStable I ν) :
    Function.Injective (fun m : Fin 4 => if I.1 m (μ m) ≤ I.1 m (ν m) then μ m else ν m) := by
  intro m1 m2 heq
  by_contra hne
  dsimp only at heq
  split_ifs at heq with h1 h2 h2
  · exact hne (μ.injective heq)
  · have hlt1 : I.1 m1 (μ m1) < I.1 m1 (ν m1) := by
      refine lt_of_le_of_ne h1 ?_
      intro he
      exact hne (ν.injective ((I.1 m1).injective he |>.symm.trans heq))
    have hlt2 : I.1 m2 (ν m2) < I.1 m2 (μ m2) := lt_of_not_ge h2
    set w := μ m1
    have hw2 : ν m2 = w := heq.symm
    have hsym1 : μ.symm w = m1 := μ.symm_apply_apply m1
    have hsym2 : ν.symm w = m2 := by rw [← hw2]; exact ν.symm_apply_apply m2
    have hne_rank : I.2 w m1 ≠ I.2 w m2 := fun h => hne ((I.2 w).injective h)
    rcases lt_or_gt_of_ne hne_rank with hw | hw
    · exact hν m1 w ⟨hlt1, by rw [hsym2]; exact hw⟩
    · exact hμ m2 w ⟨by rw [← hw2]; exact hlt2, by rw [hsym1]; exact hw⟩
  · have hlt1 : I.1 m1 (ν m1) < I.1 m1 (μ m1) := lt_of_not_ge h1
    have hlt2 : I.1 m2 (μ m2) < I.1 m2 (ν m2) := by
      refine lt_of_le_of_ne h2 ?_
      intro he
      exact hne (ν.injective (heq.trans ((I.1 m2).injective he)))
    set w := ν m1
    have hw2 : μ m2 = w := heq.symm
    have hsym1 : ν.symm w = m1 := ν.symm_apply_apply m1
    have hsym2 : μ.symm w = m2 := by rw [← hw2]; exact μ.symm_apply_apply m2
    have hne_rank : I.2 w m1 ≠ I.2 w m2 := fun h => hne ((I.2 w).injective h)
    rcases lt_or_gt_of_ne hne_rank with hw | hw
    · exact hμ m1 w ⟨hlt1, by rw [hsym2]; exact hw⟩
    · exact hν m2 w ⟨by rw [← hw2]; exact hlt2, by rw [hsym1]; exact hw⟩
  · exact hne (ν.injective heq)

private lemma joinCompat_of_stable {I : Instance 4} (h0 : I.1 0 = Equiv.refl (Fin 4))
    {μ ν : Equiv.Perm (Fin 4)} (hμ : IsStable I μ) (hν : IsStable I ν) :
    joinCompat (permToP4 (I.1 1)) (permToP4 (I.1 2)) (permToP4 (I.1 3))
      (permToP4 μ) (permToP4 ν) = true := by
  let f : Fin 4 → Fin 4 := fun m => if I.1 m (μ m) ≤ I.1 m (ν m) then μ m else ν m
  have hinj : Function.Injective f := join_injective_of_stable hμ hν
  have hf0 : (if Nat.ble (permToP4 μ).a (permToP4 ν).a then (permToP4 μ).a else (permToP4 ν).a) =
      (f 0).val := by
    change (if Nat.ble (μ 0).val (ν 0).val then (μ 0).val else (ν 0).val) =
      (if I.1 0 (μ 0) ≤ I.1 0 (ν 0) then μ 0 else ν 0).val
    rw [h0]; simp only [Equiv.refl_apply, Fin.le_iff_val_le_val, Nat.ble_eq]
    split_ifs <;> rfl
  have hf1 : (if Nat.ble (applyP4 (permToP4 (I.1 1)) (permToP4 μ).b)
      (applyP4 (permToP4 (I.1 1)) (permToP4 ν).b) then (permToP4 μ).b else (permToP4 ν).b) =
      (f 1).val := by
    change (if Nat.ble (applyP4 (permToP4 (I.1 1)) (μ 1).val)
      (applyP4 (permToP4 (I.1 1)) (ν 1).val) then (μ 1).val else (ν 1).val) =
      (if I.1 1 (μ 1) ≤ I.1 1 (ν 1) then μ 1 else ν 1).val
    rw [applyP4_permToP4, applyP4_permToP4]
    simp only [Fin.le_iff_val_le_val, Nat.ble_eq]
    split_ifs <;> rfl
  have hf2 : (if Nat.ble (applyP4 (permToP4 (I.1 2)) (permToP4 μ).c)
      (applyP4 (permToP4 (I.1 2)) (permToP4 ν).c) then (permToP4 μ).c else (permToP4 ν).c) =
      (f 2).val := by
    change (if Nat.ble (applyP4 (permToP4 (I.1 2)) (μ 2).val)
      (applyP4 (permToP4 (I.1 2)) (ν 2).val) then (μ 2).val else (ν 2).val) =
      (if I.1 2 (μ 2) ≤ I.1 2 (ν 2) then μ 2 else ν 2).val
    rw [applyP4_permToP4, applyP4_permToP4]
    simp only [Fin.le_iff_val_le_val, Nat.ble_eq]
    split_ifs <;> rfl
  have hf3 : (if Nat.ble (applyP4 (permToP4 (I.1 3)) (permToP4 μ).d)
      (applyP4 (permToP4 (I.1 3)) (permToP4 ν).d) then (permToP4 μ).d else (permToP4 ν).d) =
      (f 3).val := by
    change (if Nat.ble (applyP4 (permToP4 (I.1 3)) (μ 3).val)
      (applyP4 (permToP4 (I.1 3)) (ν 3).val) then (μ 3).val else (ν 3).val) =
      (if I.1 3 (μ 3) ≤ I.1 3 (ν 3) then μ 3 else ν 3).val
    rw [applyP4_permToP4, applyP4_permToP4]
    simp only [Fin.le_iff_val_le_val, Nat.ble_eq]
    split_ifs <;> rfl
  have h01 : (f 0).val ≠ (f 1).val := fun h => absurd (hinj (Fin.ext h)) (by decide)
  have h02 : (f 0).val ≠ (f 2).val := fun h => absurd (hinj (Fin.ext h)) (by decide)
  have h03 : (f 0).val ≠ (f 3).val := fun h => absurd (hinj (Fin.ext h)) (by decide)
  have h12 : (f 1).val ≠ (f 2).val := fun h => absurd (hinj (Fin.ext h)) (by decide)
  have h13 : (f 1).val ≠ (f 3).val := fun h => absurd (hinj (Fin.ext h)) (by decide)
  have h23 : (f 2).val ≠ (f 3).val := fun h => absurd (hinj (Fin.ext h)) (by decide)
  unfold joinCompat
  dsimp only
  rw [hf0, hf1, hf2, hf3]
  have b01 : Nat.beq (f 0).val (f 1).val = false := by
    cases hb : Nat.beq (f 0).val (f 1).val
    · rfl
    · exact (h01 (Nat.eq_of_beq_eq_true hb)).elim
  have b02 : Nat.beq (f 0).val (f 2).val = false := by
    cases hb : Nat.beq (f 0).val (f 2).val
    · rfl
    · exact (h02 (Nat.eq_of_beq_eq_true hb)).elim
  have b03 : Nat.beq (f 0).val (f 3).val = false := by
    cases hb : Nat.beq (f 0).val (f 3).val
    · rfl
    · exact (h03 (Nat.eq_of_beq_eq_true hb)).elim
  have b12 : Nat.beq (f 1).val (f 2).val = false := by
    cases hb : Nat.beq (f 1).val (f 2).val
    · rfl
    · exact (h12 (Nat.eq_of_beq_eq_true hb)).elim
  have b13 : Nat.beq (f 1).val (f 3).val = false := by
    cases hb : Nat.beq (f 1).val (f 3).val
    · rfl
    · exact (h13 (Nat.eq_of_beq_eq_true hb)).elim
  have b23 : Nat.beq (f 2).val (f 3).val = false := by
    cases hb : Nat.beq (f 2).val (f 3).val
    · rfl
    · exact (h23 (Nat.eq_of_beq_eq_true hb)).elim
  simp [b01, b02, b03, b12, b13, b23]

private def forbiddenCols (r1 r2 r3 v : P4) : List (P4 × ℕ) → List ℕ
  | [] => []
  | (u, c) :: rest =>
    if joinCompat r1 r2 r3 u v then c :: forbiddenCols r1 r2 r3 v rest
    else forbiddenCols r1 r2 r3 v rest

private lemma mem_forbiddenCols {r1 r2 r3 v : P4} :
    ∀ acc : List (P4 × ℕ), ∀ u c, (u, c) ∈ acc → joinCompat r1 r2 r3 u v = true →
      c ∈ forbiddenCols r1 r2 r3 v acc := by
  intro acc
  induction acc with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
    intro u c hmem hcomp
    rcases hd with ⟨u0, c0⟩
    dsimp only [forbiddenCols]
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [if_pos hcomp]
      exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih u c htl hcomp)
      · exact ih u c htl hcomp

private def containsNat (c : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if Nat.beq x c then true else containsNat c xs

private lemma not_mem_of_containsNat_false {c : ℕ} :
    ∀ l : List ℕ, containsNat c l = false → c ∉ l := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro h hm
    dsimp only [containsNat] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · simp at h
    · by_cases hxc : x = c
      · subst hxc; simp at h
      · have hne : Nat.beq x c = false := by
          cases hb : Nat.beq x c
          · rfl
          · exact (hxc (Nat.eq_of_beq_eq_true hb)).elim
        rw [hne] at h
        exact ih h htl

private def firstFreeFrom (forb : List ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 10
  | k, fuel + 1 => if containsNat k forb then firstFreeFrom forb (k + 1) fuel else k

private def firstFree (forb : List ℕ) : ℕ := firstFreeFrom forb 0 10

private lemma firstFreeFrom_spec (forb : List ℕ) :
    ∀ fuel k, k + fuel ≤ 10 →
      firstFreeFrom forb k fuel ≤ 10 ∧
      (firstFreeFrom forb k fuel < 10 → firstFreeFrom forb k fuel ∉ forb) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _
    exact ⟨le_rfl, fun h => by dsimp [firstFreeFrom] at h; omega⟩
  | succ fuel ih =>
    intro k hk
    dsimp only [firstFreeFrom]
    cases hc : containsNat k forb with
    | true =>
      rw [if_pos rfl]
      exact ih (k + 1) (by omega)
    | false =>
      rw [if_neg (by decide)]
      exact ⟨by omega, fun _ => not_mem_of_containsNat_false forb hc⟩

private lemma firstFree_le_ten (forb : List ℕ) : firstFree forb ≤ 10 :=
  (firstFreeFrom_spec forb 10 0 (by omega)).1

private lemma firstFree_spec {forb : List ℕ} (h : firstFree forb < 10) :
    firstFree forb ∉ forb :=
  (firstFreeFrom_spec forb 10 0 (by omega)).2 h

private def greedyCheckAux (r1 r2 r3 : P4) : List P4 → List (P4 × ℕ) → Bool
  | [], _ => true
  | v :: rest, acc =>
    let c := firstFree (forbiddenCols r1 r2 r3 v acc)
    if Nat.beq c 10 then false
    else greedyCheckAux r1 r2 r3 rest ((v, c) :: acc)

private lemma greedyCheckAux_sound (r1 r2 r3 : P4) :
    ∀ vs acc, greedyCheckAux r1 r2 r3 vs acc = true →
      (∀ u c, (u, c) ∈ acc → c < 10) →
      (∀ u c w d, (u, c) ∈ acc → (w, d) ∈ acc → u ≠ w → c = d →
        joinCompat r1 r2 r3 u w = false ∨ joinCompat r1 r2 r3 w u = false) →
      ∃ res : List (P4 × ℕ),
        (∀ x, x ∈ acc → x ∈ res) ∧
        (∀ v ∈ vs, ∃ c, (v, c) ∈ res) ∧
        (∀ u c, (u, c) ∈ res → c < 10) ∧
        (∀ u c w d, (u, c) ∈ res → (w, d) ∈ res → u ≠ w → c = d →
          joinCompat r1 r2 r3 u w = false ∨ joinCompat r1 r2 r3 w u = false) := by
  intro vs
  induction vs with
  | nil =>
    intro acc _ hlt hcol
    exact ⟨acc, fun _ hx => hx, (fun _ h => by cases h), hlt, hcol⟩
  | cons v rest ih =>
    intro acc hchk hlt hcol
    dsimp only [greedyCheckAux] at hchk
    set c := firstFree (forbiddenCols r1 r2 r3 v acc)
    have hc_ne10 : c ≠ 10 := by
      intro h10
      have hb : Nat.beq c 10 = true := by rw [h10]; rfl
      rw [if_pos hb] at hchk
      cases hchk
    have hb_false : Nat.beq c 10 = false := by
      cases hb : Nat.beq c 10
      · rfl
      · exact (hc_ne10 (Nat.eq_of_beq_eq_true hb)).elim
    rw [if_neg (by rw [hb_false]; decide)] at hchk
    have hc10 : c < 10 := by
      have := firstFree_le_ten (forbiddenCols r1 r2 r3 v acc)
      omega
    have hc_not : c ∉ forbiddenCols r1 r2 r3 v acc := firstFree_spec hc10
    have hlt' : ∀ u d, (u, d) ∈ (v, c) :: acc → d < 10 := by
      intro u d hm
      rcases List.mem_cons.mp hm with heq | htl
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hc10
      · exact hlt u d htl
    have hcol' : ∀ u c1 w c2, (u, c1) ∈ (v, c) :: acc → (w, c2) ∈ (v, c) :: acc →
        u ≠ w → c1 = c2 →
        joinCompat r1 r2 r3 u w = false ∨ joinCompat r1 r2 r3 w u = false := by
      intro u c1 w c2 hm1 hm2 hne hceq
      rcases List.mem_cons.mp hm1 with h1 | h1 <;> rcases List.mem_cons.mp hm2 with h2 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact (hne rfl).elim
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        right
        cases hj : joinCompat r1 r2 r3 w u with
        | false => rfl
        | true => exact (hc_not (hceq ▸ mem_forbiddenCols acc w c2 h2 hj)).elim
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        left
        cases hj : joinCompat r1 r2 r3 u w with
        | false => rfl
        | true => exact (hc_not (hceq.symm ▸ mem_forbiddenCols acc u c1 h1 hj)).elim
      · exact hcol u c1 w c2 h1 h2 hne hceq
    obtain ⟨res, hsub, hcov, hres_lt, hres_col⟩ := ih ((v, c) :: acc) hchk hlt' hcol'
    refine ⟨res, fun x hx => hsub x (List.mem_cons_of_mem _ hx), ?_, hres_lt, hres_col⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨c, hsub (x, c) List.mem_cons_self⟩
    · exact hcov x hrest

private def greedyCheck (r1 r2 r3 : P4) : Bool :=
  greedyCheckAux r1 r2 r3 allP4 []

private def checkAll3 (r1 r2 : P4) : List P4 → Bool
  | [] => true
  | r3 :: t3 => greedyCheck r1 r2 r3 && checkAll3 r1 r2 t3

private lemma checkAll3_sound {r1 r2 : P4} :
    ∀ l : List P4, checkAll3 r1 r2 l = true → ∀ r3 ∈ l, greedyCheck r1 r2 r3 = true := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
    intro h r3 hr3
    dsimp only [checkAll3] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr3 with rfl | htl
    · exact h.1
    · exact ih h.2 r3 htl

private def checkAll2 (r1 : P4) : List P4 → Bool
  | [] => true
  | r2 :: t2 => checkAll3 r1 r2 (r2 :: t2) && checkAll2 r1 t2

private lemma checkAll2_sound {r1 : P4} :
    ∀ l : List P4, checkAll2 r1 l = true →
      ∀ (j k : ℕ) (hj : j < l.length) (hk : k < l.length), j ≤ k →
        greedyCheck r1 l[j] l[k] = true := by
  intro l
  induction l with
  | nil => intro _ j _ hj; simp at hj
  | cons x xs ih =>
    intro h j k hj hk hjk
    dsimp only [checkAll2] at h
    simp only [Bool.and_eq_true] at h
    cases j with
    | zero =>
      exact checkAll3_sound (x :: xs) h.1 _ (List.getElem_mem hk)
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        exact ih h.2 j k (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
          (Nat.le_of_succ_le_succ hjk)

private def checkOne (i1 : ℕ) : Bool :=
  match allP4.drop i1 with
  | [] => true
  | r1 :: t1 => checkAll2 r1 (r1 :: t1)

private lemma checkOne_sound {i1 i2 i3 : ℕ} (h1 : i1 < allP4.length) (h2 : i2 < allP4.length)
    (h3 : i3 < allP4.length) (h12 : i1 ≤ i2) (h23 : i2 ≤ i3) (hok : checkOne i1 = true) :
    greedyCheck allP4[i1] allP4[i2] allP4[i3] = true := by
  have hdrop : allP4.drop i1 = allP4[i1] :: allP4.drop (i1 + 1) := List.drop_eq_getElem_cons h1
  unfold checkOne at hok
  rw [hdrop] at hok
  have hlen : (allP4.drop i1).length = allP4.length - i1 := List.length_drop
  have hj : i2 - i1 < (allP4[i1] :: allP4.drop (i1 + 1)).length := by
    rw [← hdrop, hlen]; omega
  have hk : i3 - i1 < (allP4[i1] :: allP4.drop (i1 + 1)).length := by
    rw [← hdrop, hlen]; omega
  have hres := checkAll2_sound _ hok (i2 - i1) (i3 - i1) hj hk (by omega)
  have hget2 : (allP4[i1] :: allP4.drop (i1 + 1))[i2 - i1] = allP4[i2] := by
    have heq : (allP4[i1] :: allP4.drop (i1 + 1))[i2 - i1] =
        (allP4.drop i1)[i2 - i1]'(by rw [hlen]; omega) := by
      congr 1; exact hdrop.symm
    rw [heq, List.getElem_drop]
    congr 1; omega
  have hget3 : (allP4[i1] :: allP4.drop (i1 + 1))[i3 - i1] = allP4[i3] := by
    have heq : (allP4[i1] :: allP4.drop (i1 + 1))[i3 - i1] =
        (allP4.drop i1)[i3 - i1]'(by rw [hlen]; omega) := by
      congr 1; exact hdrop.symm
    rw [heq, List.getElem_drop]
    congr 1; omega
  rwa [hget2, hget3] at hres

private lemma chk0 : checkOne 0 = true := by decide +kernel
private lemma chk1 : checkOne 1 = true := by decide +kernel
private lemma chk2 : checkOne 2 = true := by decide +kernel
private lemma chk3 : checkOne 3 = true := by decide +kernel
private lemma chk4 : checkOne 4 = true := by decide +kernel
private lemma chk5 : checkOne 5 = true := by decide +kernel
private lemma chk6 : checkOne 6 = true := by decide +kernel
private lemma chk7 : checkOne 7 = true := by decide +kernel
private lemma chk8 : checkOne 8 = true := by decide +kernel
private lemma chk9 : checkOne 9 = true := by decide +kernel
private lemma chk10 : checkOne 10 = true := by decide +kernel
private lemma chk11 : checkOne 11 = true := by decide +kernel
private lemma chk12_15 :
    checkOne 12 = true ∧ checkOne 13 = true ∧ checkOne 14 = true ∧ checkOne 15 = true := by
  decide +kernel
private lemma chk16_23 :
    checkOne 16 = true ∧ checkOne 17 = true ∧ checkOne 18 = true ∧ checkOne 19 = true ∧
    checkOne 20 = true ∧ checkOne 21 = true ∧ checkOne 22 = true ∧ checkOne 23 = true := by
  decide +kernel

private lemma checkOne_all {i1 : ℕ} (hi1 : i1 < 24) : checkOne i1 = true := by
  interval_cases i1
  · exact chk0
  · exact chk1
  · exact chk2
  · exact chk3
  · exact chk4
  · exact chk5
  · exact chk6
  · exact chk7
  · exact chk8
  · exact chk9
  · exact chk10
  · exact chk11
  · exact chk12_15.1
  · exact chk12_15.2.1
  · exact chk12_15.2.2.1
  · exact chk12_15.2.2.2
  · exact chk16_23.1
  · exact chk16_23.2.1
  · exact chk16_23.2.2.1
  · exact chk16_23.2.2.2.1
  · exact chk16_23.2.2.2.2.1
  · exact chk16_23.2.2.2.2.2.1
  · exact chk16_23.2.2.2.2.2.2.1
  · exact chk16_23.2.2.2.2.2.2.2

private lemma numStable_le_of_normalized (I : Instance 4)
    (h0 : I.1 0 = Equiv.refl (Fin 4))
    (h12 : allP4.idxOf (permToP4 (I.1 1)) ≤ allP4.idxOf (permToP4 (I.1 2)))
    (h23 : allP4.idxOf (permToP4 (I.1 2)) ≤ allP4.idxOf (permToP4 (I.1 3))) :
    numStable I ≤ 10 := by
  classical
  have hlen : allP4.length = 24 := by decide
  have hm1 := permToP4_mem_allP4 (I.1 1)
  have hm2 := permToP4_mem_allP4 (I.1 2)
  have hm3 := permToP4_mem_allP4 (I.1 3)
  have hi1 : allP4.idxOf (permToP4 (I.1 1)) < allP4.length := List.idxOf_lt_length_of_mem hm1
  have hi2 : allP4.idxOf (permToP4 (I.1 2)) < allP4.length := List.idxOf_lt_length_of_mem hm2
  have hi3 : allP4.idxOf (permToP4 (I.1 3)) < allP4.length := List.idxOf_lt_length_of_mem hm3
  have hgc : greedyCheck (permToP4 (I.1 1)) (permToP4 (I.1 2)) (permToP4 (I.1 3)) = true := by
    have h := checkOne_sound hi1 hi2 hi3 h12 h23 (checkOne_all (by omega))
    rwa [List.getElem_idxOf hi1, List.getElem_idxOf hi2, List.getElem_idxOf hi3] at h
  obtain ⟨res, _, hcov, hres_lt, hres_col⟩ :=
    greedyCheckAux_sound (permToP4 (I.1 1)) (permToP4 (I.1 2)) (permToP4 (I.1 3))
      allP4 [] hgc (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  have hex : ∀ μ : {μ : Equiv.Perm (Fin 4) // IsStable I μ},
      ∃ c : Fin 10, (permToP4 μ.1, c.val) ∈ res := by
    intro μ
    obtain ⟨c, hc⟩ := hcov (permToP4 μ.1) (permToP4_mem_allP4 μ.1)
    exact ⟨⟨c, hres_lt _ _ hc⟩, hc⟩
  choose f hf using hex
  have hfinj : Function.Injective f := by
    intro μ ν heq
    by_contra hne
    have hpne : permToP4 μ.1 ≠ permToP4 ν.1 := fun h => hne (Subtype.ext (permToP4_injective h))
    have hbad := hres_col _ _ _ _ (hf μ) (hf ν) hpne (congrArg Fin.val heq)
    rcases hbad with h1 | h2
    · have ht := joinCompat_of_stable h0 μ.2 ν.2
      rw [h1] at ht; cases ht
    · have ht := joinCompat_of_stable h0 ν.2 μ.2
      rw [h2] at ht; cases ht
  unfold numStable
  rw [Nat.card_eq_fintype_card]
  have := Fintype.card_le_of_injective f hfinj
  simpa using this

private lemma numStable_relabel_women (I : Instance 4) (σ : Equiv.Perm (Fin 4)) :
    numStable I = numStable (fun m => σ.trans (I.1 m), fun w => I.2 (σ w)) := by
  let I' : Instance 4 := (fun m => σ.trans (I.1 m), fun w => I.2 (σ w))
  have hiff : ∀ μ : Equiv.Perm (Fin 4), IsStable I μ ↔ IsStable I' (μ.trans σ.symm) := by
    intro μ
    constructor
    · intro h m w' hblk
      refine h m (σ w') ?_
      simpa [I', Equiv.trans_apply, Equiv.symm_trans_apply] using hblk
    · intro h m w hblk
      refine h m (σ.symm w) ?_
      simpa [I', Equiv.trans_apply, Equiv.symm_trans_apply] using hblk
  let e : {μ : Equiv.Perm (Fin 4) // IsStable I μ} ≃
      {μ : Equiv.Perm (Fin 4) // IsStable I' μ} :=
    { toFun := fun μ => ⟨μ.1.trans σ.symm, (hiff μ.1).mp μ.2⟩
      invFun := fun ν => ⟨ν.1.trans σ, (hiff (ν.1.trans σ)).mpr (by
        have hEq : (ν.1.trans σ).trans σ.symm = ν.1 := by ext x; simp
        rw [hEq]; exact ν.2)⟩
      left_inv := fun μ => Subtype.ext (by ext x; simp)
      right_inv := fun ν => Subtype.ext (by ext x; simp) }
  exact Nat.card_congr e

private lemma numStable_relabel_men (I : Instance 4) (τ : Equiv.Perm (Fin 4)) :
    numStable I = numStable (fun m => I.1 (τ m), fun w => τ.trans (I.2 w)) := by
  let I' : Instance 4 := (fun m => I.1 (τ m), fun w => τ.trans (I.2 w))
  have hiff : ∀ μ : Equiv.Perm (Fin 4), IsStable I μ ↔ IsStable I' (τ.trans μ) := by
    intro μ
    constructor
    · intro h m w hblk
      refine h (τ m) w ?_
      simpa [I', Equiv.trans_apply, Equiv.symm_trans_apply] using hblk
    · intro h m w hblk
      refine h (τ.symm m) w ?_
      simpa [I', Equiv.trans_apply, Equiv.symm_trans_apply] using hblk
  let e : {μ : Equiv.Perm (Fin 4) // IsStable I μ} ≃
      {μ : Equiv.Perm (Fin 4) // IsStable I' μ} :=
    { toFun := fun μ => ⟨τ.trans μ.1, (hiff μ.1).mp μ.2⟩
      invFun := fun ν => ⟨τ.symm.trans ν.1, (hiff (τ.symm.trans ν.1)).mpr (by
        have hEq : τ.trans (τ.symm.trans ν.1) = ν.1 := by ext x; simp
        rw [hEq]; exact ν.2)⟩
      left_inv := fun μ => Subtype.ext (by ext x; simp)
      right_inv := fun ν => Subtype.ext (by ext x; simp) }
  exact Nat.card_congr e

private lemma exists_sort_perm_123 (f : Fin 4 → ℕ) :
    ∃ τ : Equiv.Perm (Fin 4), τ 0 = 0 ∧ f (τ 1) ≤ f (τ 2) ∧ f (τ 2) ≤ f (τ 3) := by
  let p23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let p12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let p13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let p312 : Equiv.Perm (Fin 4) := p12.trans p23
  let p231 : Equiv.Perm (Fin 4) := p23.trans p12
  have h23 : p23 0 = 0 ∧ p23 1 = 1 ∧ p23 2 = 3 ∧ p23 3 = 2 := by decide
  have h12 : p12 0 = 0 ∧ p12 1 = 2 ∧ p12 2 = 1 ∧ p12 3 = 3 := by decide
  have h13 : p13 0 = 0 ∧ p13 1 = 3 ∧ p13 2 = 2 ∧ p13 3 = 1 := by decide
  have h312 : p312 0 = 0 ∧ p312 1 = 3 ∧ p312 2 = 1 ∧ p312 3 = 2 := by decide
  have h231 : p231 0 = 0 ∧ p231 1 = 2 ∧ p231 2 = 3 ∧ p231 3 = 1 := by decide
  by_cases hab : f 1 ≤ f 2
  · by_cases hbc : f 2 ≤ f 3
    · exact ⟨Equiv.refl _, rfl, hab, hbc⟩
    · by_cases hac : f 1 ≤ f 3
      · exact ⟨p23, h23.1, by rw [h23.2.1, h23.2.2.1]; omega, by rw [h23.2.2.1, h23.2.2.2]; omega⟩
      · exact ⟨p312, h312.1, by rw [h312.2.1, h312.2.2.1]; omega, by rw [h312.2.2.1, h312.2.2.2]; omega⟩
  · by_cases hac : f 1 ≤ f 3
    · exact ⟨p12, h12.1, by rw [h12.2.1, h12.2.2.1]; omega, by rw [h12.2.2.1, h12.2.2.2]; omega⟩
    · by_cases hbc : f 2 ≤ f 3
      · exact ⟨p231, h231.1, by rw [h231.2.1, h231.2.2.1]; omega, by rw [h231.2.2.1, h231.2.2.2]; omega⟩
      · exact ⟨p13, h13.1, by rw [h13.2.1, h13.2.2.1]; omega, by rw [h13.2.2.1, h13.2.2.2]; omega⟩

private lemma h1_proof : ∀ I : Instance 4, numStable I ≤ 10 := by
  intro I
  let σ : Equiv.Perm (Fin 4) := (I.1 0).symm
  let I1 : Instance 4 := (fun m => σ.trans (I.1 m), fun w => I.2 (σ w))
  have hI1 : numStable I = numStable I1 := numStable_relabel_women I σ
  have hI1_0 : I1.1 0 = Equiv.refl (Fin 4) := by
    ext x
    simp [I1, σ]
  obtain ⟨τ, hτ0, h12, h23⟩ :=
    exists_sort_perm_123 (fun m => allP4.idxOf (permToP4 (I1.1 m)))
  let I2 : Instance 4 := (fun m => I1.1 (τ m), fun w => τ.trans (I1.2 w))
  have hI2 : numStable I1 = numStable I2 := numStable_relabel_men I1 τ
  have hI2_0 : I2.1 0 = Equiv.refl (Fin 4) := by
    simp [I2, hτ0, hI1_0]
  rw [hI1, hI2]
  exact numStable_le_of_normalized I2 hI2_0 h12 h23

end OMA.P_oeis_a351413_c2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a351413_c2_R1_H3_R1.H1 :=
  OMA.P_oeis_a351413_c2_R1_H3_R1_H1.h1_proof
