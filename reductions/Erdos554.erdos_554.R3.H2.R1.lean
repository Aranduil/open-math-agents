import OMAReductions.R_Erdos554_erdos_554_R3

-- Credit: @Qwert-ly
/-!
# Weighted deletion from finite schedules

The two short cycles require schedules only on minimal obstructions.
For longer cycles, growth of monochromatic balls suffices.
The ball colouring proof below is adapted from @iLc0's ACJMR proof
in Erdos554.erdos_554.variants.acjmr.lean.
-/

namespace OMA.R_Erdos554_erdos_554_R3_H2_R1

open Finset Filter SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let b := ⌊(k : ℝ) ^ (1 / 3 : ℝ) / (Real.log k)^2⌋₊
    let s := Nat.sqrt k
    ∀ (N : ℕ) (C : TopEdgeLabeling (Fin N) (Fin k)),
      (∀ i, ¬ (cycleGraph 5).IsContained (C.labelGraph i)) →
      ∀ U : Finset (Fin N), 2 ≤ U.card →
      (∀ X : Finset (Fin N), X ⊂ U →
        (∑ v ∈ X, b ^ (k - (univ.filter fun i : Fin k =>
          ∃ y ∈ X, (C.labelGraph i).Adj v y).card)) ≤ b^k) →
      (∀ (A : Finset (Fin N × Fin k)) (B : Finset (Fin N)),
        (∀ v ∈ U, v ∈ B ∨ ∃ z ∈ A, z.1 ∈ U ∧ (v = z.1 ∨ (C.labelGraph z.2).Adj z.1 v)) →
        b^(s+2) < 6^2 * (b^s * A.card + s * B.card)) →
      (∀ (i : Fin k) (X : Finset (Fin N)), X ⊆ U → X.Nonempty →
        (∀ v ∈ X, ∃ y ∈ X, (C.labelGraph i).Adj v y) →
        (∀ v ∈ X, ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ X) →
        ¬ ∃ f : Fin N → Fin b, ∀ v ∈ X, ∀ y ∈ X, (C.labelGraph i).Adj v y → f v ≠ f y) →
      let L := fun (v : Fin N) (Y : Finset (Fin N)) =>
        (univ.filter fun i : Fin k => (∃ y ∈ U, (C.labelGraph i).Adj v y) ∧
          ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ Y).card
      ∃ (m : ℕ) (T : Fin m → Finset (Fin N)) (r c : Fin m → ℕ),
        0 < m ∧ m ≤ U.card ∧
        (∀ j, (T j).Nonempty ∧ T j ⊆ U ∧ 1 ≤ r j ∧ r j ≤ s ∧
          0 < c j ∧ c j ≤ U.card.factorial * b^(s * U.card)) ∧
        (∀ j, ∀ x ∈ T j, ∃ v ∈ U, v ∉ T j ∧
          L v ((T j).erase x) < r j ∧ r j ≤ L v (T j)) ∧
        ∀ v ∈ U, (∑ j, if v ∈ T j then c j else 0) ≤
          ∑ j, if v ∉ T j ∧ r j ≤ L v (T j)
          then (b^(r j) - 1) * c j else 0

def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let b := ⌊(k : ℝ) ^ (1 / 3 : ℝ) / (Real.log k)^2⌋₊
    let s := Nat.sqrt k
    ∀ (N : ℕ) (C : TopEdgeLabeling (Fin N) (Fin k)),
      (∀ i, ¬ (cycleGraph 7).IsContained (C.labelGraph i)) →
      ∀ U : Finset (Fin N), 2 ≤ U.card →
      (∀ X : Finset (Fin N), X ⊂ U →
        (∑ v ∈ X, b ^ (k - (univ.filter fun i : Fin k =>
          ∃ y ∈ X, (C.labelGraph i).Adj v y).card)) ≤ b^k) →
      (∀ (A : Finset (Fin N × Fin k)) (B : Finset (Fin N)),
        (∀ v ∈ U, v ∈ B ∨ ∃ z ∈ A, z.1 ∈ U ∧ (v = z.1 ∨ (C.labelGraph z.2).Adj z.1 v)) →
        b^(s+3) < 10^3 * (b^s * A.card + s * B.card)) →
      (∀ (i : Fin k) (X : Finset (Fin N)), X ⊆ U → X.Nonempty →
        (∀ v ∈ X, ∃ y ∈ X, (C.labelGraph i).Adj v y) →
        (∀ v ∈ X, ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ X) →
        ¬ ∃ f : Fin N → Fin b, ∀ v ∈ X, ∀ y ∈ X, (C.labelGraph i).Adj v y → f v ≠ f y) →
      let L := fun (v : Fin N) (Y : Finset (Fin N)) =>
        (univ.filter fun i : Fin k => (∃ y ∈ U, (C.labelGraph i).Adj v y) ∧
          ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ Y).card
      ∃ (m : ℕ) (T : Fin m → Finset (Fin N)) (r c : Fin m → ℕ),
        0 < m ∧ m ≤ U.card ∧
        (∀ j, (T j).Nonempty ∧ T j ⊆ U ∧ 1 ≤ r j ∧ r j ≤ s ∧
          0 < c j ∧ c j ≤ U.card.factorial * b^(s * U.card)) ∧
        (∀ j, ∀ x ∈ T j, ∃ v ∈ U, v ∉ T j ∧
          L v ((T j).erase x) < r j ∧ r j ≤ L v (T j)) ∧
        ∀ v ∈ U, (∑ j, if v ∈ T j then c j else 0) ≤
          ∑ j, if v ∉ T j ∧ r j ≤ L v (T j)
          then (b^(r j) - 1) * c j else 0

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Boule de rayon `d` autour de `v` dans `U` pour la relation `R` (voisinages itérés). -/
private noncomputable def ball (R : V → V → Prop) (U : Finset V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | d + 1 => ball R U v d ∪ U.filter (fun y => ∃ x ∈ ball R U v d, R x y)

section

omit [Fintype V]

private lemma wb_mono (A : V → V → Prop) (U : Finset V) (v : V) :
    Monotone (ball A U v) := by
  apply monotone_nat_of_le_succ
  intro i
  exact subset_union_left

private lemma wb_root (A : V → V → Prop) (U : Finset V) (v : V) (i : ℕ) :
    v ∈ ball A U v i :=
  wb_mono A U v (Nat.zero_le i) (by simp [ball])

private lemma wb_sub (A : V → V → Prop) {U : Finset V} {v : V} (hv : v ∈ U) (i : ℕ) :
    ball A U v i ⊆ U := by
  induction i with
  | zero => simpa [ball]
  | succ i ih => exact union_subset ih (filter_subset _ _)

private lemma wb_next {A : V → V → Prop} {U : Finset V} {v x y : V} {i : ℕ}
    (hx : x ∈ ball A U v i) (hy : y ∈ U) (h : A x y) : y ∈ ball A U v (i + 1) :=
  mem_union_right _ (mem_filter.mpr ⟨hy, x, hx, h⟩)

private lemma wb_prev {A : V → V → Prop} {U : Finset V} {v x : V} (hv : v ∈ U)
    (hxv : x ≠ v) {i : ℕ} (hx : x ∈ ball A U v i) : ∃ y ∈ U, A y x := by
  induction i with
  | zero => simp [ball, hxv] at hx
  | succ i ih =>
    rcases mem_union.mp hx with h | h
    · exact ih h
    · obtain ⟨_, y, hy, h⟩ := mem_filter.mp h
      exact ⟨y, wb_sub A hv i hy, h⟩

omit [DecidableEq V] in
/-- Une fibre porte au moins le poids moyen. -/
private lemma w_fibre {m : ℕ} (hm : 1 ≤ m) (S : Finset V) (f : V → Fin m) (w : V → ℕ) :
    ∃ a, (∑ x ∈ S, w x) ≤ m * ∑ x ∈ S.filter (fun x => f x = a), w x := by
  classical
  let F (a : Fin m) := ∑ x ∈ S.filter (fun x => f x = a), w x
  obtain ⟨a, _, ha⟩ := univ.exists_max_image F ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨a, ?_⟩
  calc
    _ = ∑ b, F b := (sum_fiberwise_of_maps_to (fun x (_ : x ∈ S) => mem_univ (f x)) w).symm
    _ ≤ ∑ _b : Fin m, F a := sum_le_sum ha
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin]

end

/-- Fenêtre : parmi `2ℓ - 1` hauteurs comprises entre 1 et ℓ, une fenêtre qui contient le maximum
a pour longueur exactement `2ℓ + 1 - 2·max`. -/
private lemma window (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a : ℕ → ℕ)
    (ha : ∀ r, r < 2 * ℓ - 1 → 1 ≤ a r ∧ a r ≤ ℓ) :
    ∃ s r t, s ≤ r ∧ r < t ∧ t ≤ 2 * ℓ - 1 ∧ t - s + 2 * a r = 2 * ℓ + 1 ∧
      ∀ r', s ≤ r' → r' < t → a r' ≤ a r := by
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.range (2 * ℓ - 1)) a
    ⟨0, by rw [Finset.mem_range]; omega⟩
  rw [Finset.mem_range] at hr
  obtain ⟨h1, h2⟩ := ha r hr
  refine ⟨min r (2 * ℓ - 1 - (2 * ℓ + 1 - 2 * a r)), r,
    min r (2 * ℓ - 1 - (2 * ℓ + 1 - 2 * a r)) + (2 * ℓ + 1 - 2 * a r), ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · intro r' hr1 hr2
    exact hmax r' (Finset.mem_range.mpr (by omega))

omit [Fintype V] [DecidableEq V] in
private lemma cycle_of_indexed_loop (G : SimpleGraph V) (n : ℕ) (f : ℕ → V)
    (hclose : f n = f 0)
    (hstep : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (hdist : ∀ i j, i < j → j < n → f i ≠ f j) :
    cycleGraph n ⊑ G := by
  refine ⟨⟨⟨fun i ↦ f i.val, ?_⟩, ?_⟩⟩
  · have hdir (x y : Fin n) (h : (x - y).val = 1) : G.Adj (f y.val) (f x.val) := by
      by_cases hle : y ≤ x
      · rw [Fin.sub_val_of_le hle] at h
        have hx : x.val = y.val + 1 := by omega
        rw [hx]
        exact hstep _ y.isLt
      · have hlt : x < y := lt_of_not_ge hle
        rw [Fin.coe_sub_iff_lt.mpr hlt] at h
        have h₁ := x.isLt
        have h₂ := y.isLt
        have hx : x.val = 0 := by omega
        have hy : y.val + 1 = n := by omega
        have ha := hstep _ h₂
        rwa [hy, hclose, ← hx] at ha
    intro x y h
    rcases cycleGraph_adj'.mp h with h | h
    · exact (hdir x y h).symm
    · exact hdir y x h
  · intro i j he
    change f i.val = f j.val at he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hdist _ _ h j.isLt he).elim
    · exact h
    · exact (hdist _ _ h i.isLt he.symm).elim

omit [Fintype V] [DecidableEq V] in
/-- Deux branches d'un arbre qui se séparent juste sous leur ancêtre commun, refermées par un
chemin de la couche `d`, donnent un cycle de longueur `2M + (t - s)`. -/
private lemma cycle_of_branches (G : SimpleGraph V) (depth : V → ℕ) (par : V → V) (d : ℕ)
    (hpar : ∀ y, 1 ≤ depth y → depth y ≤ d → G.Adj (par y) y ∧ depth (par y) + 1 = depth y)
    (seq : ℕ → V) (s t : ℕ) (hst : s < t)
    (hdep : ∀ r, s ≤ r → r ≤ t → depth (seq r) = d)
    (hadj : ∀ r, s ≤ r → r < t → G.Adj (seq r) (seq (r + 1)))
    (hinj : ∀ r r', s ≤ r → r ≤ t → s ≤ r' → r' ≤ t → seq r = seq r' → r = r')
    (M : ℕ) (hM1 : 1 ≤ M) (hMd : M ≤ d)
    (hmeet : par^[M] (seq s) = par^[M] (seq t))
    (hsplit : par^[M - 1] (seq s) ≠ par^[M - 1] (seq t)) :
    cycleGraph (2 * M + (t - s)) ⊑ G := by
  let b := M + (t - s)
  let N := 2 * M + (t - s)
  have hb : M < b := by dsimp [b]; omega
  have hN : N = b + M := by dsimp [b, N]; omega
  have hbt : s + (b - M) = t := by dsimp [b]; omega
  have hs := hdep s le_rfl (by omega)
  have ht := hdep t (by omega) le_rfl
  have dep (x : V) (hx : depth x = d) (i : ℕ) (hi : i ≤ M) :
      depth (par^[i] x) + i = d := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      have h := ih (by omega)
      have hp := (hpar (par^[i] x) (by omega) (by omega)).2
      rw [Function.iterate_succ_apply']
      omega
  have step (x : V) (hx : depth x = d) (i : ℕ) (hi : i < M) :
      G.Adj (par^[i+1] x) (par^[i] x) := by
    have h := dep x hx i (by omega)
    rw [Function.iterate_succ_apply']
    exact (hpar _ (by omega) (by omega)).1
  have disj (k : ℕ) (hk : k < M) : par^[k] (seq s) ≠ par^[k] (seq t) := by
    intro he
    have he' := congrArg (par^[M - 1 - k]) he
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at he'
    exact hsplit (by simpa [show M - 1 - k + k = M - 1 by omega] using he')
  let f (i : ℕ) : V :=
    if i < M then par^[M-i] (seq s)
    else if i ≤ b then seq (s + (i-M)) else par^[i-b] (seq t)
  have leftSeg (i : ℕ) (hi : i ≤ M) : f i = par^[M-i] (seq s) := by
    rcases lt_or_eq_of_le hi with hi | rfl
    · simp [f, hi]
    · simp [f, hb.le]
  have midSeg (i : ℕ) (h₁ : M ≤ i) (h₂ : i ≤ b) : f i = seq (s + (i-M)) := by
    simp [f, not_lt.mpr h₁, h₂]
  have rightSeg (i : ℕ) (hi : b ≤ i) : f i = par^[i-b] (seq t) := by
    rcases lt_or_eq_of_le hi with hi | rfl
    · simp [f, show ¬i < M by omega, not_le.mpr hi]
    · simp [f, show ¬b < M by omega, hbt]
  have mdep (i : ℕ) (hi : M ≤ i) (hi' : i ≤ b) : depth (f i) = d := by
    rw [midSeg _ hi hi']
    exact hdep _ (by omega) (by omega)
  have ldep (i : ℕ) (hi : i ≤ M) : depth (f i) + (M-i) = d := by
    rw [leftSeg _ hi]
    exact dep _ hs _ (by omega)
  have rdep (i : ℕ) (hi : b ≤ i) (hi' : i ≤ N) : depth (f i) + (i-b) = d := by
    rw [rightSeg _ hi]
    exact dep _ ht _ (by omega)
  apply cycle_of_indexed_loop G N f
  · rw [rightSeg N (by omega), leftSeg 0 (by omega)]
    simpa [show N - b = M by omega] using hmeet.symm
  · intro i hi
    by_cases h₁ : i < M
    · rw [leftSeg i (by omega), leftSeg (i+1) (by omega)]
      have ha := step _ hs (M - (i+1)) (by omega)
      rwa [show M - (i+1) + 1 = M - i by omega] at ha
    by_cases h₂ : i < b
    · rw [midSeg i (by omega) (by omega), midSeg (i+1) (by omega) (by omega)]
      have ha := hadj (s + (i-M)) (by omega) (by omega)
      rwa [show s + (i-M) + 1 = s + (i+1-M) by omega] at ha
    · rw [rightSeg i (by omega), rightSeg (i+1) (by omega)]
      have ha := (step _ ht (i-b) (by omega)).symm
      rwa [show i - b + 1 = i + 1 - b by omega] at ha
  · intro i j hij hj he
    have hdepth := congrArg depth he
    by_cases hj₁ : j < M
    · have := ldep i (by omega)
      have := ldep j (by omega)
      omega
    by_cases hj₂ : j ≤ b
    · have := mdep j (by omega) hj₂
      by_cases hi₁ : i < M
      · have := ldep i (by omega)
        omega
      · rw [midSeg i (by omega) (by omega), midSeg j (by omega) hj₂] at he
        have := hinj _ _ (by omega) (by omega) (by omega) (by omega) he
        omega
    have hr := rdep j (by omega) (by omega)
    by_cases hi₁ : i < M
    · have hl := ldep i (by omega)
      have hidx : M-i = j-b := by omega
      rw [leftSeg i (by omega), rightSeg j (by omega), hidx] at he
      exact disj (j-b) (by omega) he
    by_cases hi₂ : i ≤ b
    · have := mdep i (by omega) hi₂
      omega
    · have := rdep i (by omega) (by omega)
      omega

/-- Clé de l'ordre en profondeur : en base `card V`, les chiffres sont `x`, son parent, son
grand-parent… ; le chiffre de poids fort est l'ancêtre le plus haut. -/
private noncomputable def key (par : V → V) (e : ℕ) (x : V) : ℕ :=
  ∑ i ∈ Finset.range e, ((Fintype.equivFin V) (par^[i] x) : ℕ) * (Fintype.card V) ^ i

omit [DecidableEq V] in
private lemma key_add (par : V → V) (m e : ℕ) (x : V) :
    key par (m + e) x = key par m x + Fintype.card V ^ m * key par e (par^[m] x) := by
  unfold key
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [add_comm m j, Function.iterate_add_apply, pow_add]
  ring

omit [DecidableEq V] in
private lemma key_lt (par : V → V) (m : ℕ) (x : V) : key par m x < Fintype.card V ^ m := by
  induction m with
  | zero => simp [key]
  | succ m ih =>
    have h2 : ((Fintype.equivFin V) (par^[m] x) : ℕ) + 1 ≤ Fintype.card V := Fin.is_lt _
    have e : key par (m + 1) x = key par m x +
        ((Fintype.equivFin V) (par^[m] x) : ℕ) * Fintype.card V ^ m := by
      unfold key
      rw [Finset.sum_range_succ]
    have h3 := Nat.mul_le_mul_right (Fintype.card V ^ m) h2
    rw [e, pow_succ]
    nlinarith

omit [DecidableEq V] in
private lemma key_mod (par : V → V) (m e : ℕ) (x : V) :
    key par (m + e) x % Fintype.card V ^ m = key par m x := by
  rw [key_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (key_lt par m x)]

omit [DecidableEq V] in
private lemma key_div (par : V → V) (m e : ℕ) (x : V) (hV : 0 < Fintype.card V) :
    key par (m + e) x / Fintype.card V ^ m = key par e (par^[m] x) := by
  rw [key_add, Nat.add_mul_div_left _ _ (pow_pos hV m), Nat.div_eq_of_lt (key_lt par m x),
    zero_add]

omit [DecidableEq V] in
private lemma key_inj (par : V → V) (d : ℕ) (hd : 1 ≤ d) (x y : V)
    (h : key par d x = key par d y) : x = y := by
  have hm := key_mod par 1 (d - 1) x
  have hm' := key_mod par 1 (d - 1) y
  rw [show 1 + (d - 1) = d by omega] at hm hm'
  rw [h, hm'] at hm
  have h1 : ∀ z : V, key par 1 z = ((Fintype.equivFin V) z : ℕ) := by
    intro z
    simp [key]
  rw [h1, h1] at hm
  exact (Fintype.equivFin V).injective (Fin.ext hm.symm)

omit [DecidableEq V] in
/-- Les descendants d'un même sommet forment un intervalle pour la clé. -/
private lemma key_interval (par : V → V) (d m : ℕ) (hm : m < d) (x y w : V)
    (hxy : key par d x ≤ key par d y) (hyw : key par d y ≤ key par d w)
    (hxw : par^[m] x = par^[m] w) : par^[m] y = par^[m] x := by
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hd : d = m + (d - m) := by omega
  have e1 := key_div par m (d - m) x hV
  have e2 := key_div par m (d - m) y hV
  have e3 := key_div par m (d - m) w hV
  rw [← hd] at e1 e2 e3
  have h1 : key par d x / Fintype.card V ^ m ≤ key par d y / Fintype.card V ^ m :=
    Nat.div_le_div_right hxy
  have h2 : key par d y / Fintype.card V ^ m ≤ key par d w / Fintype.card V ^ m :=
    Nat.div_le_div_right hyw
  rw [e1, e2] at h1
  rw [e2, e3, ← hxw] at h2
  exact key_inj par (d - m) (by omega) _ _ (le_antisymm h2 h1)

/-- Chemin croissant pour la clé, à `m` sommets de `W`, qui finit en `x`. -/
private def incPath (G : SimpleGraph V) (par : V → V) (d : ℕ) (W : Finset V)
    (x : V) (m : ℕ) : Prop :=
  ∃ g : ℕ → V, g (m - 1) = x ∧ ∀ r, r < m → g r ∈ W ∧
    (r + 1 < m → G.Adj (g r) (g (r + 1)) ∧ key par d (g r) < key par d (g (r + 1)))

omit [Fintype V] [DecidableEq V] in
private lemma iterate_lift (par : V → V) (j j' : ℕ) (z z' : V) (hj : j ≤ j')
    (h : par^[j] z = par^[j] z') : par^[j'] z = par^[j'] z' := by
  have h' := congrArg (par^[j' - j]) h
  rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hj] at h'

omit [DecidableEq V] in
/-- Sans cycle de longueur `2ℓ + 1`, un chemin croissant de la couche a au plus `2ℓ - 1` sommets. -/
private lemma incPath_bound (G : SimpleGraph V) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hfree : ¬ cycleGraph (2 * ℓ + 1) ⊑ G)
    (depth : V → ℕ) (par : V → V) (d : ℕ) (hd1 : 1 ≤ d) (hdℓ : d ≤ ℓ)
    (hpar : ∀ y, 1 ≤ depth y → depth y ≤ d → G.Adj (par y) y ∧ depth (par y) + 1 = depth y)
    (hroot : ∀ x y, depth x = 0 → depth y = 0 → x = y)
    (W : Finset V) (hW : ∀ x ∈ W, depth x = d) (x : V) (m : ℕ)
    (hP : incPath G par d W x m) : m ≤ 2 * ℓ - 1 := by
  by_contra hm
  obtain ⟨g, -, hg⟩ := hP
  have hW' : ∀ r, r < 2 * ℓ → g r ∈ W := fun r hr => (hg r (by omega)).1
  have hadj' : ∀ r, r + 1 < 2 * ℓ → G.Adj (g r) (g (r + 1)) :=
    fun r hr => ((hg r (by omega)).2 (by omega)).1
  have hkey : ∀ r, r + 1 < 2 * ℓ → key par d (g r) < key par d (g (r + 1)) :=
    fun r hr => ((hg r (by omega)).2 (by omega)).2
  have strict : ∀ r n, r + n + 1 < 2 * ℓ → key par d (g r) < key par d (g (r + n + 1)) := by
    intro r n
    induction n with
    | zero => intro h; exact hkey r h
    | succ n ih =>
      intro h
      have h2 := hkey (r + n + 1) (by omega)
      rw [show r + n + 1 + 1 = r + (n + 1) + 1 by omega] at h2
      exact (ih (by omega)).trans h2
  have mono : ∀ r r', r ≤ r' → r' < 2 * ℓ → key par d (g r) ≤ key par d (g r') := by
    intro r r' h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [h]
    · have h3 := strict r (r' - r - 1) (by omega)
      rw [show r + (r' - r - 1) + 1 = r' by omega] at h3
      exact h3.le
  have inj : ∀ r r', r < 2 * ℓ → r' < 2 * ℓ → g r = g r' → r = r' := by
    intro r r' h1 h2 he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h3 := strict r (r' - r - 1) (by omega)
      rw [show r + (r' - r - 1) + 1 = r' by omega, he] at h3
      exact lt_irrefl _ h3
    · have h3 := strict r' (r - r' - 1) (by omega)
      rw [show r' + (r - r' - 1) + 1 = r by omega, he] at h3
      exact lt_irrefl _ h3
  have dep : ∀ z, depth z = d → ∀ i, i ≤ d → depth (par^[i] z) + i = d := by
    intro z hz i
    induction i with
    | zero => intro _; simpa using hz
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have hp := (hpar (par^[i] z) (by omega) (by omega)).2
      rw [Function.iterate_succ_apply']
      omega
  have top : ∀ r, r + 1 < 2 * ℓ → par^[d] (g r) = par^[d] (g (r + 1)) := by
    intro r hr
    apply hroot
    · have := dep _ (hW _ (hW' r (by omega))) d le_rfl
      omega
    · have := dep _ (hW _ (hW' (r + 1) hr)) d le_rfl
      omega
  have hex : ∀ r, ∃ j, 1 ≤ j ∧ (r + 1 < 2 * ℓ → par^[j] (g r) = par^[j] (g (r + 1))) :=
    fun r => ⟨d, hd1, top r⟩
  obtain ⟨s, r, t, hsr, hrt, ht, hlen, hmax⟩ := window ℓ hℓ (fun r => Nat.find (hex r))
    (fun r _ => ⟨(Nat.find_spec (hex r)).1, (Nat.find_min' (hex r) ⟨hd1, top r⟩).trans hdℓ⟩)
  set M := Nat.find (hex r) with hMdef
  have hM1 : 1 ≤ M := (Nat.find_spec (hex r)).1
  have hMd : M ≤ d := Nat.find_min' (hex r) ⟨hd1, top r⟩
  have step : ∀ r', s ≤ r' → r' < t → par^[M] (g r') = par^[M] (g (r' + 1)) := by
    intro r' h1 h2
    exact iterate_lift par _ _ _ _ (hmax r' h1 h2) ((Nat.find_spec (hex r')).2 (by omega))
  have chain : ∀ n, s + n ≤ t → par^[M] (g s) = par^[M] (g (s + n)) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      rw [ih (by omega)]
      have h2 := step (s + n) (by omega) (by omega)
      rwa [Nat.add_assoc] at h2
  have hmeet : par^[M] (g s) = par^[M] (g t) := by
    have h2 := chain (t - s) (by omega)
    rwa [show s + (t - s) = t by omega] at h2
  have hsplit : par^[M - 1] (g s) ≠ par^[M - 1] (g t) := by
    intro he
    have e1 := key_interval par d (M - 1) (by omega) (g s) (g r) (g t)
      (mono s r hsr (by omega)) (mono r t hrt.le (by omega)) he
    have e2 := key_interval par d (M - 1) (by omega) (g s) (g (r + 1)) (g t)
      (mono s (r + 1) (by omega) (by omega)) (mono (r + 1) t hrt (by omega)) he
    have e3 : par^[M - 1] (g r) = par^[M - 1] (g (r + 1)) := e1.trans e2.symm
    by_cases hM : M = 1
    · simp only [hM, Nat.sub_self, Function.iterate_zero, id_eq] at e3
      have := inj r (r + 1) (by omega) (by omega) e3
      omega
    · exact Nat.find_min (hex r) (show M - 1 < Nat.find (hex r) by omega) ⟨by omega, fun _ => e3⟩
  have hcyc := cycle_of_branches G depth par d hpar g s t (by omega)
    (fun r' _ h2 => hW _ (hW' r' (by omega)))
    (fun r' _ h2 => hadj' r' (by omega))
    (fun r1 r2 _ h2 _ h4 he => inj r1 r2 (by omega) (by omega) he)
    M hM1 hMd hmeet hsplit
  rw [show 2 * M + (t - s) = 2 * ℓ + 1 by omega] at hcyc
  exact hfree hcyc

omit [DecidableEq V] in
/-- Borne d'EFRS : sans cycle de longueur `2ℓ + 1`, la couche de profondeur `d ≤ ℓ` d'un arbre
enraciné se colore avec `2ℓ - 1` couleurs. -/
private lemma efrs (G : SimpleGraph V) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hfree : ¬ cycleGraph (2 * ℓ + 1) ⊑ G)
    (depth : V → ℕ) (par : V → V) (d : ℕ) (hd1 : 1 ≤ d) (hdℓ : d ≤ ℓ)
    (hpar : ∀ y, 1 ≤ depth y → depth y ≤ d → G.Adj (par y) y ∧ depth (par y) + 1 = depth y)
    (hroot : ∀ x y, depth x = 0 → depth y = 0 → x = y)
    (W : Finset V) (hW : ∀ x ∈ W, depth x = d) :
    ∃ g : V → Fin (2 * ℓ - 1), ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → g x ≠ g y := by
  have bound := incPath_bound G ℓ hℓ hfree depth par d hd1 hdℓ hpar hroot W hW
  have P1 : ∀ x ∈ W, incPath G par d W x 1 :=
    fun x hx => ⟨fun _ => x, rfl, fun r _ => ⟨hx, fun h => by omega⟩⟩
  have colspec : ∀ x ∈ W,
      incPath G par d W x (Nat.findGreatest (incPath G par d W x) (2 * ℓ - 1)) :=
    fun x hx => Nat.findGreatest_spec (by omega) (P1 x hx)
  have colpos : ∀ x ∈ W, 1 ≤ Nat.findGreatest (incPath G par d W x) (2 * ℓ - 1) :=
    fun x hx => Nat.le_findGreatest (by omega) (P1 x hx)
  have extend : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → key par d x < key par d y →
      Nat.findGreatest (incPath G par d W x) (2 * ℓ - 1) + 1 ≤
        Nat.findGreatest (incPath G par d W y) (2 * ℓ - 1) := by
    intro x hx y hy hxy hk
    have hc1 := colpos x hx
    obtain ⟨g, hg1, hg2⟩ := colspec x hx
    set c := Nat.findGreatest (incPath G par d W x) (2 * ℓ - 1) with hc
    have hP : incPath G par d W y (c + 1) := by
      refine ⟨fun r => if r < c then g r else y, by simp, ?_⟩
      intro r hr
      by_cases hr' : r < c
      · refine ⟨by simpa [hr'] using (hg2 r hr').1, fun hr2 => ?_⟩
        by_cases hr3 : r + 1 < c
        · simpa [hr', hr3] using (hg2 r hr').2 hr3
        · have hrc : r = c - 1 := by omega
          simp only [hr', hr3, if_true, if_false]
          rw [hrc, hg1]
          exact ⟨hxy, hk⟩
      · refine ⟨by simpa [hr'] using hy, fun hr2 => by omega⟩
    exact Nat.le_findGreatest (bound y _ hP) hP
  refine ⟨fun x => ⟨Nat.findGreatest (incPath G par d W x) (2 * ℓ - 1) - 1, by
    have := Nat.findGreatest_le (P := incPath G par d W x) (2 * ℓ - 1)
    omega⟩, ?_⟩
  intro x hx y hy hxy he
  have he' : Nat.findGreatest (incPath G par d W x) (2 * ℓ - 1) - 1 =
      Nat.findGreatest (incPath G par d W y) (2 * ℓ - 1) - 1 := congrArg Fin.val he
  have hne : x ≠ y := G.ne_of_adj hxy
  have hk : key par d x ≠ key par d y := fun h => hne (key_inj par d hd1 x y h)
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · have h1 := extend x hx y hy hxy h
    have h2 := colpos x hx
    omega
  · have h1 := extend y hy x hx hxy.symm h
    have h2 := colpos y hy
    omega

private lemma ball_colouring_of (G : SimpleGraph V) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hefrs : ∀ (depth : V → ℕ) (par : V → V) (d : ℕ), 1 ≤ d → d ≤ ℓ →
      (∀ y, 1 ≤ depth y → depth y ≤ d → G.Adj (par y) y ∧ depth (par y) + 1 = depth y) →
      (∀ x y, depth x = 0 → depth y = 0 → x = y) →
      ∀ (W : Finset V), (∀ x ∈ W, depth x = d) →
      ∃ g : V → Fin (2 * ℓ - 1), ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → g x ≠ g y)
    (U : Finset V) (v : V) (hv : v ∈ U) (d : ℕ) (hd : d ≤ ℓ) :
    ∃ f : V → Fin (4 * ℓ - 2), ∀ x ∈ ball G.Adj U v d, ∀ y ∈ ball G.Adj U v d,
      G.Adj x y → f x ≠ f y := by
  classical
  let B := ball G.Adj U v
  have suc (i : ℕ) : B (i+1) = B i ∪ U.filter (fun y => ∃ x ∈ B i, G.Adj x y) := rfl
  have subU (i : ℕ) : B i ⊆ U := by
    induction i with
    | zero => simpa [B, ball] using hv
    | succ i ih =>
      intro y hy
      rw [suc, Finset.mem_union] at hy
      exact hy.elim (fun h => ih h) (fun h => (Finset.mem_filter.mp h).1)
  have step (i : ℕ) {x y : V} (hx : x ∈ B i) (hy : y ∈ U) (hxy : G.Adj x y) : y ∈ B (i+1) := by
    rw [suc]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, x, hx, hxy⟩)
  let depth (x : V) := if h : ∃ i, x ∈ B i then Nat.find h else d + 1
  have leDepth {x : V} {i : ℕ} (hx : x ∈ B i) : depth x ≤ i := by
    have h : ∃ j, x ∈ B j := ⟨i, hx⟩
    simpa only [depth, dif_pos h] using (Nat.find_le (h := h) hx)
  have memDepth {x : V} (hx : depth x ≤ d) : x ∈ B (depth x) := by
    by_cases h : ∃ j, x ∈ B j
    · simpa only [depth, dif_pos h] using Nat.find_spec h
    · simp only [depth, dif_neg h] at hx
      omega
  have root {x : V} (hx : depth x = 0) : x = v := by
    have h := memDepth (x := x) (by omega)
    rw [hx] at h
    simpa [B, ball] using h
  let Pred (y x : V) : Prop :=
    1 ≤ depth y → depth y ≤ d → G.Adj x y ∧ depth x + 1 = depth y
  have predEx (y : V) : ∃ x, Pred y x := by
    by_cases hy : 1 ≤ depth y ∧ depth y ≤ d
    · obtain ⟨hy1, hyd⟩ := hy
      let k := depth y - 1
      have hk : k + 1 = depth y := by dsimp [k]; omega
      have hm := memDepth hyd
      have hyU := subU _ hm
      rw [← hk, suc, Finset.mem_union] at hm
      rcases hm with hm | hm
      · have hbad := leDepth hm
        omega
      · obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.mp hm).2
        have hle := leDepth hx
        have hx' := memDepth (x := x) (by omega)
        have hge := leDepth (step _ hx' hyU hxy)
        exact ⟨x, fun _ _ => ⟨hxy, by omega⟩⟩
    · exact ⟨y, fun h₁ h₂ => (hy ⟨h₁, h₂⟩).elim⟩
  choose par hpar using predEx
  let W (e : ℕ) := Finset.univ.filter (fun y : V => depth y = e)
  have memW {x : V} {e : ℕ} : x ∈ W e ↔ depth x = e := by simp [W]
  let Proper (e : ℕ) (g : V → Fin (2 * ℓ - 1)) : Prop :=
    1 ≤ e → e ≤ d → ∀ x ∈ W e, ∀ y ∈ W e, G.Adj x y → g x ≠ g y
  have colours (e : ℕ) : ∃ g, Proper e g := by
    by_cases he : 1 ≤ e ∧ e ≤ d
    · obtain ⟨g, hg⟩ := hefrs depth par e he.1 (he.2.trans hd)
          (fun y h₁ h₂ => hpar y h₁ (h₂.trans he.2))
          (fun _ _ hx hy => (root hx).trans (root hy).symm) (W e) (fun _ h => memW.mp h)
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨fun _ => ⟨0, by omega⟩, fun h₁ h₂ => (he ⟨h₁, h₂⟩).elim⟩
  choose g hg using colours
  let a (x : V) := (g (depth x) x).val
  have alt (x : V) : a x < 2 * ℓ - 1 := (g (depth x) x).isLt
  let f (x : V) : Fin (4 * ℓ - 2) :=
    ⟨if depth x % 2 = 0 then a x else (2 * ℓ - 1) + a x, by have := alt x; split <;> omega⟩
  refine ⟨f, ?_⟩
  intro x hx y hy hxy heq
  have hxd := leDepth hx
  have hyd := leDepth hy
  have h₁ := leDepth (step _ (memDepth hxd) (subU d hy) hxy)
  have h₂ := leDepth (step _ (memDepth hyd) (subU d hx) hxy.symm)
  have hval := congrArg Fin.val heq
  change (if depth x % 2 = 0 then a x else (2 * ℓ - 1) + a x) =
    (if depth y % 2 = 0 then a y else (2 * ℓ - 1) + a y) at hval
  have hax := alt x
  have hay := alt y
  have h : depth x = depth y ∧ a x = a y := by
    split at hval <;> split at hval <;> constructor <;> omega
  by_cases hz : depth x = 0
  · exact hxy.ne ((root hz).trans (root (h.1.symm.trans hz)).symm)
  · apply hg (depth x) (by omega) hxd x (memW.mpr rfl) y (memW.mpr h.1.symm) hxy
    apply Fin.ext
    have ha := h.2
    change (g (depth x) x).val = (g (depth y) y).val at ha
    rwa [← h.1] at ha

/-- Les boules de rayon `d ≤ ℓ` se colorent avec `4ℓ - 2` couleurs (couches paires et impaires). -/
private lemma ball_colouring (G : SimpleGraph V) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hfree : ¬ cycleGraph (2 * ℓ + 1) ⊑ G) (U : Finset V) (v : V) (hv : v ∈ U)
    (d : ℕ) (hd : d ≤ ℓ) :
    ∃ f : V → Fin (4 * ℓ - 2), ∀ x ∈ ball G.Adj U v d, ∀ y ∈ ball G.Adj U v d,
      G.Adj x y → f x ≠ f y := by
  exact ball_colouring_of G ℓ hℓ (fun depth par e he1 heℓ hpar hroot W hW =>
    efrs G ℓ hℓ hfree depth par e he1 heℓ hpar hroot W hW) U v hv d hd

variable {N k n b : ℕ}

private def Good (b : ℕ) (C : TopEdgeLabeling (Fin N) (Fin k))
    (U : Finset (Fin N)) (w : Fin N → ℕ) : Prop :=
  ∃ (r : ℕ) (S T : Finset (Fin N)), 0 < r ∧ r ≤ Nat.sqrt k ∧
    S.Nonempty ∧ T.Nonempty ∧ S ⊆ U ∧ T ⊆ U ∧ Disjoint S T ∧
    (∀ v ∈ S, ∃ D : Finset (Fin k), r ≤ D.card ∧ ∀ i ∈ D,
      (∃ x ∈ U, (C.labelGraph i).Adj v x) ∧
      ∀ x ∈ U, (C.labelGraph i).Adj v x → x ∈ T) ∧
    (∑ v ∈ T, w v) + (∑ v ∈ S, w v) ≤ b^r * ∑ v ∈ S, w v

private def Schedule (n k b : ℕ) : Prop :=
  let s := Nat.sqrt k
  ∀ (N : ℕ) (C : TopEdgeLabeling (Fin N) (Fin k)),
    (∀ i, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i)) →
    ∀ U : Finset (Fin N), 2 ≤ U.card →
    (∀ X : Finset (Fin N), X ⊂ U →
      (∑ v ∈ X, b ^ (k - (univ.filter fun i : Fin k =>
        ∃ y ∈ X, (C.labelGraph i).Adj v y).card)) ≤ b^k) →
    (∀ (A : Finset (Fin N × Fin k)) (B : Finset (Fin N)),
      (∀ v ∈ U, v ∈ B ∨ ∃ z ∈ A, z.1 ∈ U ∧ (v = z.1 ∨ (C.labelGraph z.2).Adj z.1 v)) →
      b^(s+n) < (4*n-2)^n * (b^s * A.card + s * B.card)) →
    (∀ (i : Fin k) (X : Finset (Fin N)), X ⊆ U → X.Nonempty →
      (∀ v ∈ X, ∃ y ∈ X, (C.labelGraph i).Adj v y) →
      (∀ v ∈ X, ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ X) →
      ¬ ∃ f : Fin N → Fin b, ∀ v ∈ X, ∀ y ∈ X, (C.labelGraph i).Adj v y → f v ≠ f y) →
    let L := fun (v : Fin N) (Y : Finset (Fin N)) =>
      (univ.filter fun i : Fin k => (∃ y ∈ U, (C.labelGraph i).Adj v y) ∧
        ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ Y).card
    ∃ (m : ℕ) (T : Fin m → Finset (Fin N)) (r c : Fin m → ℕ),
      0 < m ∧ m ≤ U.card ∧
      (∀ j, (T j).Nonempty ∧ T j ⊆ U ∧ 1 ≤ r j ∧ r j ≤ s ∧
        0 < c j ∧ c j ≤ U.card.factorial * b^(s * U.card)) ∧
      (∀ j, ∀ x ∈ T j, ∃ v ∈ U, v ∉ T j ∧
        L v ((T j).erase x) < r j ∧ r j ≤ L v (T j)) ∧
      ∀ v ∈ U, (∑ j, if v ∈ T j then c j else 0) ≤
        ∑ j, if v ∉ T j ∧ r j ≤ L v (T j)
        then (b^(r j) - 1) * c j else 0

private lemma potential (hb : 1 ≤ b) (C : TopEdgeLabeling (Fin N) (Fin k))
    (U : Finset (Fin N))
    (ih : ∀ X ⊂ U, 2 ≤ X.card → ∀ w : Fin N → ℕ, (∀ v ∈ X, 0 < w v) → Good b C X w) :
    ∀ X : Finset (Fin N), X ⊂ U →
      (∑ v ∈ X, b ^ (k - (univ.filter fun i : Fin k =>
        ∃ y ∈ X, (C.labelGraph i).Adj v y).card)) ≤ b^k := by
  let P := fun U : Finset (Fin N) => fun v : Fin N =>
    univ.filter fun i : Fin k => ∃ x ∈ U, (C.labelGraph i).Adj v x
  let w := fun U v => b ^ (k - (P U v).card)
  have hmono : ∀ U V, U ⊆ V → ∀ v, P U v ⊆ P V v := by
    intro U V h v i hi
    obtain ⟨hu,x,hx,hc⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hu,x,h hx,hc⟩
  intro X hX
  induction X using Finset.strongInductionOn with
  | _ X smaller =>
    by_cases hsmall : X.card < 2
    · rcases (show X.card = 0 ∨ X.card = 1 by omega) with h | h
      · rw [card_eq_zero.mp h, sum_empty]
        exact Nat.zero_le _
      obtain ⟨v, rfl⟩ := card_eq_one.mp h
      rw [sum_singleton]
      exact Nat.pow_le_pow_right hb (Nat.sub_le _ _)
    obtain ⟨r,S,T,_,_,_,htne,hs,ht,hst,hl,hcost⟩ :=
      ih X hX (le_of_not_gt hsmall) (w X) (fun _ _ => Nat.pow_pos hb)
    have hloss : ∀ v ∈ S, (P (X \ T) v).card + r ≤ (P X v).card := by
      intro v hv
      obtain ⟨D,hD,hd⟩ := hl v hv
      have hsub : D ⊆ P X v := fun i hi => mem_filter.mpr ⟨mem_univ _,(hd i hi).1⟩
      have hdis : Disjoint (P (X \ T) v) D := by
        refine disjoint_left.mpr ?_
        intro i hi hi'
        obtain ⟨_,x,hx,hc⟩ := mem_filter.mp hi
        obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
        exact hn ((hd i hi').2 x hu hc)
      have hcard := card_le_card (union_subset (hmono (X \ T) X sdiff_subset v) hsub)
      rw [card_union_of_disjoint hdis] at hcard
      omega
    exact (OMA.R_Erdos554_erdos_554_R3.charge hb P hmono w (fun _ _ => rfl)
      hs ht hst hloss hcost).trans
      (smaller _ (sdiff_ssubset ht htne) (Finset.ssubset_of_subset_of_ssubset sdiff_subset hX))

variable {C : TopEdgeLabeling (Fin N) (Fin k)} {U : Finset (Fin N)} {w : Fin N → ℕ}

-- A heaviest colour class in X survives deletion of its complement in Y.
private lemma expand_weight (bad : ¬ Good b C U w) (hs : 1 ≤ Nat.sqrt k)
    (hw : ∀ v ∈ U, 0 < w v) (i : Fin k) {m : ℕ} (hm : 1 ≤ m)
    {X Y : Finset (Fin N)} (hne : X.Nonempty) (hxy : X ⊆ Y) (hy : Y ⊆ U)
    (ha : ∀ v ∈ X, ∃ y ∈ U, (C.labelGraph i).Adj v y)
    (hc : ∀ v ∈ X, ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ Y)
    (f : Fin N → Fin m)
    (hf : ∀ x ∈ X, ∀ y ∈ X, (C.labelGraph i).Adj x y → f x ≠ f y) :
    b * (∑ v ∈ X, w v) < m * ∑ v ∈ Y, w v := by
  obtain ⟨a, h⟩ := w_fibre hm X f w
  let I := X.filter fun x => f x = a
  change (∑ v ∈ X, w v) ≤ m * ∑ v ∈ I, w v at h
  have hi : I ⊆ X := filter_subset _ _
  have hiy : I ⊆ Y := hi.trans hxy
  have ine : I.Nonempty := by
    by_contra he
    have hp := sum_pos (fun v hv => hw v (hy (hxy hv))) hne
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, mul_zero] at h
    exact hp.not_ge h
  have conf : ∀ x ∈ I, ∀ y ∈ U, (C.labelGraph i).Adj x y → y ∈ Y \ I := by
    intro x hx y huy hadj
    refine mem_sdiff.mpr ⟨hc x (hi hx) y huy hadj, fun hiy' => ?_⟩
    exact hf x (hi hx) y (hi hiy') hadj
      ((mem_filter.mp hx).2.trans (mem_filter.mp hiy').2.symm)
  have ht : (Y \ I).Nonempty := by
    obtain ⟨x, hx⟩ := ine
    obtain ⟨y, hy', hxy'⟩ := ha x (hi hx)
    exact ⟨y, conf x hx y hy' hxy'⟩
  have step : b * (∑ v ∈ I, w v) < ∑ v ∈ Y, w v := by
    by_contra! hle
    apply bad
    refine ⟨1, I, Y \ I, by decide, hs, ine, ht, hiy.trans hy,
      sdiff_subset.trans hy, disjoint_left.mpr (fun _ hx ht' => (mem_sdiff.mp ht').2 hx),
      ?_, ?_⟩
    · intro x hx
      refine ⟨{i}, by simp, ?_⟩
      intro j hj
      rw [mem_singleton.mp hj]
      exact ⟨ha x (hi hx), conf x hx⟩
    · rw [pow_one, sum_sdiff hiy]
      exact hle
  calc
    _ ≤ b * (m * ∑ v ∈ I, w v) := Nat.mul_le_mul_left _ h
    _ = m * (b * ∑ v ∈ I, w v) := by rw [mul_left_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left step hm

private lemma star_bound (hn : 2 ≤ n) (hs : 1 ≤ Nat.sqrt k)
    (free : ∀ i, ¬ (cycleGraph (2*n+1)).IsContained (C.labelGraph i))
    (bad : ¬ Good b C U w) (hw : ∀ v ∈ U, 0 < w v)
    {v : Fin N} (hv : v ∈ U) (i : Fin k)
    (ha : ∃ y ∈ U, (C.labelGraph i).Adj v y) :
    b^n * (∑ x ∈ ball (C.labelGraph i).Adj U v 1, w x) <
      (4*n-2)^n * ∑ x ∈ U, w x := by
  let G := C.labelGraph i
  let B := ball G.Adj U v
  let W (d : ℕ) := ∑ x ∈ B d, w x
  let q := 4*n-2
  have hq : 1 ≤ q := by unfold q; omega
  have step (j : ℕ) (hj : j ≤ n) : b * W j < q * W (j+1) := by
    obtain ⟨f, hf⟩ := ball_colouring G n (by omega) (free i) U v hv j hj
    refine expand_weight bad hs hw i hq (X := B j) (Y := B (j+1))
      ⟨v, wb_root _ _ _ _⟩ (wb_mono _ _ _ (Nat.le_succ j)) (wb_sub _ hv _) ?_ ?_ f hf
    · intro x hx
      by_cases he : x = v
      · subst x
        exact ha
      obtain ⟨y, hy, hyx⟩ := wb_prev (A := G.Adj) hv he (i := j) hx
      exact ⟨y, hy, hyx.symm⟩
    · exact fun x hx y hy h => wb_next (A := G.Adj) (i := j) hx hy h
  have grow (d : ℕ) (hd : d ≤ n) : b^d * W 1 ≤ q^d * W (d+1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        _ = b * (b^d * W 1) := by rw [pow_succ', mul_assoc]
        _ ≤ b * (q^d * W (d+1)) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = q^d * (b * W (d+1)) := by rw [mul_left_comm]
        _ ≤ q^d * (q * W (d+1+1)) := Nat.mul_le_mul_left _ (step _ hd).le
        _ = _ := by rw [pow_succ q, mul_assoc]
  have last : b * W (n-1+1) < q * W (n+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact step n le_rfl
  calc
    _ = b * (b^(n-1) * W 1) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ ≤ b * (q^(n-1) * W (n-1+1)) := Nat.mul_le_mul_left _ (grow _ (by omega))
    _ = q^(n-1) * (b * W (n-1+1)) := by rw [mul_left_comm]
    _ < q^(n-1) * (q * W (n+1)) := Nat.mul_lt_mul_of_pos_left last (Nat.pow_pos hq)
    _ = q^n * W (n+1) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (wb_sub G.Adj hv (n+1)))

-- Strict upper bounds can be added over an overlapping cover.
private lemma cover_cost {α : Type} (X : Finset (Fin N)) (hx : X.Nonempty)
    (A : Finset α) (F : α → Finset (Fin N)) (cost : α → ℕ) (d : ℕ)
    (cov : ∀ x ∈ X, ∃ a ∈ A, x ∈ F a)
    (price : ∀ a ∈ A, d * (∑ x ∈ F a, w x) < cost a) :
    d * (∑ x ∈ X, w x) < ∑ a ∈ A, cost a := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨a, ha, _⟩ := cov v hv
  have bound : (∑ x ∈ X, w x) ≤ ∑ a ∈ A, ∑ x ∈ F a, w x := by
    calc
      _ ≤ ∑ x ∈ X, ∑ a ∈ A, if x ∈ F a then w x else 0 := by
        refine sum_le_sum fun x h => ?_
        obtain ⟨j, hj, hjx⟩ := cov x h
        exact le_trans (le_of_eq (show w x = (if x ∈ F j then w x else 0) from (if_pos hjx).symm))
          (single_le_sum (f := fun a => if x ∈ F a then w x else 0)
            (fun _ _ => Nat.zero_le _) hj)
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun j _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset fun x h => (mem_filter.mp h).2
  refine (Nat.mul_le_mul_left d bound).trans_lt ?_
  rw [mul_sum]
  exact sum_lt_sum_of_nonempty ⟨a, ha⟩ price

private noncomputable def active (C : TopEdgeLabeling (Fin N) (Fin k))
    (U : Finset (Fin N)) (v : Fin N) : Finset (Fin k) :=
  univ.filter fun i => ∃ y ∈ U, (C.labelGraph i).Adj v y

private lemma active_ne (C : TopEdgeLabeling (Fin N) (Fin k))
    (hu : 2 ≤ U.card) (v : Fin N) : (active C U v).Nonempty := by
  obtain ⟨y, hy, hyv⟩ := exists_mem_ne hu v
  exact ⟨C.get v y hyv.symm, mem_filter.mpr ⟨mem_univ _, y, hy,
    (TopEdgeLabeling.labelGraph_adj v y).mpr ⟨hyv.symm, rfl⟩⟩⟩

private def StarPrices (C : TopEdgeLabeling (Fin N) (Fin k)) (U : Finset (Fin N))
    (w : Fin N → ℕ) (d p : ℕ) : Prop :=
  ∀ v ∈ U, ∀ i ∈ active C U v, d * (∑ x ∈ ball (C.labelGraph i).Adj U v 1, w x) < p

private lemma many_colours {d q : ℕ} (hu : 2 ≤ U.card)
    (hp : StarPrices C U w d (q * ∑ x ∈ U, w x)) {v : Fin N} (hv : v ∈ U) :
    d < q * (active C U v).card := by
  have cov : ∀ x ∈ U, ∃ i ∈ active C U v, x ∈ ball (C.labelGraph i).Adj U v 1 := by
    intro x hx
    by_cases he : v = x
    · subst x
      obtain ⟨i, hi⟩ := active_ne C hu v
      exact ⟨i, hi, wb_root _ _ _ _⟩
    let i := C.get v x he
    have hadj : (C.labelGraph i).Adj v x :=
      (TopEdgeLabeling.labelGraph_adj v x).mpr ⟨he, rfl⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, x, hx, hadj⟩,
      wb_next (wb_root _ _ v 0) hx hadj⟩
  have h := cover_cost (w := w) U ⟨v, hv⟩ (active C U v)
    (fun i => ball (C.labelGraph i).Adj U v 1) (fun _ => q * ∑ x ∈ U, w x) d cov (hp v hv)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (∑ x ∈ U, w x))
  rw [sum_const, Nat.nsmul_eq_mul, ← mul_assoc, mul_comm _ q] at h
  exact h

private lemma point_cost {s d p : ℕ} (hs : 1 ≤ s) (hsk : s ≤ Nat.sqrt k)
    (bad : ¬ Good b C U w) (hp : StarPrices C U w d p)
    {v : Fin N} (hv : v ∈ U) (hcount : s ≤ (active C U v).card) :
    b^s * d * w v < s * p := by
  obtain ⟨D, hD, hsize⟩ := exists_subset_card_eq hcount
  have hne : D.Nonempty := card_pos.mp (by omega)
  let F := fun i => ball (C.labelGraph i).Adj U v 1
  let X := U.filter fun x => ∃ i ∈ D, x ∈ F i
  have hvx : v ∈ X := by
    obtain ⟨i, hi⟩ := hne
    exact mem_filter.mpr ⟨hv, i, hi, wb_root _ _ _ _⟩
  have hn : ∀ i ∈ D, (∃ y ∈ U, (C.labelGraph i).Adj v y) ∧
      ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ X.erase v := by
    intro i hi
    refine ⟨(mem_filter.mp (hD hi)).2, ?_⟩
    intro y hy hy'
    exact mem_erase.mpr ⟨hy'.ne.symm,
      mem_filter.mpr ⟨hy, i, hi, wb_next (wb_root _ _ v 0) hy hy'⟩⟩
  have ht : (X.erase v).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨y, hy, h⟩ := (hn i hi).1
    exact ⟨y, (hn i hi).2 y hy h⟩
  have hcost : b^s * w v ≤ ∑ x ∈ X, w x := by
    by_contra! h
    apply bad
    refine ⟨s, {v}, X.erase v, hs, hsk, singleton_nonempty _, ht, singleton_subset_iff.mpr hv,
      fun _ hx => (mem_filter.mp (mem_erase.mp hx).2).1, ?_, ?_, ?_⟩
    · exact disjoint_left.mpr fun x hx he => (mem_erase.mp he).1 (mem_singleton.mp hx)
    · intro x hx
      rw [mem_singleton.mp hx]
      exact ⟨D, hsize.ge, hn⟩
    · rw [sum_singleton, sum_erase_add _ _ hvx]
      exact h.le
  calc
    _ = d * (b^s * w v) := by rw [mul_comm (b^s), mul_assoc]
    _ ≤ d * ∑ x ∈ X, w x := Nat.mul_le_mul_left _ hcost
    _ < ∑ _i ∈ D, p := cover_cost (w := w) X ⟨v, hvx⟩ D F (fun _ => p) d
      (fun _ hx => (mem_filter.mp hx).2) (fun i hi => hp v hv i (hD hi))
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, hsize]

private lemma mixed_cover {d q s : ℕ} (hu : 2 ≤ U.card)
    (hb : 1 ≤ b) (hp : StarPrices C U w d (q * ∑ x ∈ U, w x))
    (point : ∀ v ∈ U, b^s * d * w v < s * (q * ∑ x ∈ U, w x))
    (A : Finset (Fin N × Fin k)) (B : Finset (Fin N))
    (cov : ∀ v ∈ U, v ∈ B ∨ ∃ z ∈ A, z.1 ∈ U ∧ (v = z.1 ∨ (C.labelGraph z.2).Adj z.1 v)) :
    b^s * d < q * (b^s * A.card + s * B.card) := by
  obtain ⟨u, hu', _⟩ := one_lt_card.mp hu
  let anchor (v : Fin N) := if v ∈ U then v else u
  have han (v) : anchor v ∈ U := by
    unfold anchor
    split
    · assumption
    · exact hu'
  have pick (v : Fin N) (i : Fin k) :
      ∃ j ∈ active C U v, i ∈ active C U v → j = i := by
    by_cases h : i ∈ active C U v
    · exact ⟨i, h, fun _ => rfl⟩
    obtain ⟨j, hj⟩ := active_ne C hu v
    exact ⟨j, hj, fun hi => (h hi).elim⟩
  choose col hcol heq using pick
  let W := ∑ x ∈ U, w x
  let F : (Fin N × Fin k) ⊕ Fin N → Finset (Fin N) :=
    Sum.elim (fun z => ball (C.labelGraph (col (anchor z.1) z.2)).Adj U (anchor z.1) 1)
      (fun v => {anchor v})
  let price : (Fin N × Fin k) ⊕ Fin N → ℕ :=
    Sum.elim (fun _ => b^s * (q * W)) (fun _ => s * (q * W))
  have hcov : ∀ x ∈ U, ∃ a ∈ A.disjSum B, x ∈ F a := by
    intro x hx
    rcases cov x hx with h | ⟨z, hz, hu₁, hadj⟩
    · refine ⟨Sum.inr x, inr_mem_disjSum.mpr h, ?_⟩
      change x ∈ ({anchor x} : Finset (Fin N))
      rw [mem_singleton, show anchor x = x from if_pos hx]
    refine ⟨Sum.inl z, inl_mem_disjSum.mpr hz, ?_⟩
    change x ∈ ball (C.labelGraph (col (anchor z.1) z.2)).Adj U (anchor z.1) 1
    rw [show anchor z.1 = z.1 from if_pos hu₁]
    rcases hadj with h | h
    · rw [h]
      exact wb_root _ _ _ _
    have hc : z.2 ∈ active C U z.1 := mem_filter.mpr ⟨mem_univ _, x, hx, h⟩
    rw [heq _ _ hc]
    exact wb_next (wb_root _ _ _ 0) hx h
  have hprice : ∀ a ∈ A.disjSum B, b^s * d * (∑ x ∈ F a, w x) < price a := by
    intro a _
    cases a with
    | inl z =>
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (hp _ (han z.1) _ (hcol _ z.2)) (Nat.pow_pos hb)
    | inr v =>
      change b^s * d * (∑ x ∈ ({anchor v} : Finset (Fin N)), w x) < s * (q * W)
      rw [sum_singleton]
      exact point _ (han v)
  have h := cover_cost (w := w) U ⟨u, hu'⟩ (A.disjSum B) F price (b^s * d) hcov hprice
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le W)
  refine lt_of_lt_of_eq h ?_
  rw [sum_disjSum]
  change (∑ _z ∈ A, b^s * (q * W)) + (∑ _v ∈ B, s * (q * W)) = _
  simp only [sum_const, Nat.nsmul_eq_mul]
  ring

private noncomputable def lost (C : TopEdgeLabeling (Fin N) (Fin k))
    (U : Finset (Fin N)) (v : Fin N) (T : Finset (Fin N)) : Finset (Fin k) :=
  univ.filter fun i => (∃ y ∈ U, (C.labelGraph i).Adj v y) ∧
    ∀ y ∈ U, (C.labelGraph i).Adj v y → y ∈ T

private lemma weighted (U : Finset (Fin N)) (w : Fin N → ℕ)
    (P : Fin N → Prop) [DecidablePred P] (c : ℕ) :
    (∑ x ∈ U, (if P x then c else 0) * w x) =
      c * ∑ x ∈ U.filter P, w x := by
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

private lemma use_schedule {m : ℕ} (hb : 1 ≤ b) (hw : ∀ v ∈ U, 0 < w v)
    (T : Fin m → Finset (Fin N)) (r c : Fin m → ℕ) (hm : 0 < m)
    (rows : ∀ j, (T j).Nonempty ∧ T j ⊆ U ∧ 1 ≤ r j ∧ r j ≤ Nat.sqrt k ∧ 0 < c j)
    (balance : ∀ v ∈ U, (∑ j, if v ∈ T j then c j else 0) ≤
      ∑ j, if v ∉ T j ∧ r j ≤ (lost C U v (T j)).card
      then (b^(r j) - 1) * c j else 0) : Good b C U w := by
  let P (j : Fin m) (x : Fin N) := x ∉ T j ∧ r j ≤ (lost C U x (T j)).card
  let S (j : Fin m) := U.filter (P j)
  by_contra bad
  have fail (j : Fin m) :
      (b^(r j) - 1) * (∑ x ∈ S j, w x) < ∑ x ∈ T j, w x := by
    obtain ⟨ht, htu, hr, hrs, _⟩ := rows j
    by_contra! h
    have hs : (S j).Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he, sum_empty, mul_zero] at h
      exact (sum_pos (fun x hx => hw x (htu hx)) ht).not_ge h
    apply bad
    refine ⟨r j, S j, T j, hr, hrs, hs, ht, filter_subset _ _, htu, ?_, ?_, ?_⟩
    · exact disjoint_left.mpr fun _ hx => (mem_filter.mp hx).2.1
    · intro x hx
      exact ⟨lost C U x (T j), (mem_filter.mp hx).2.2, fun _ hi => (mem_filter.mp hi).2⟩
    · calc
        _ ≤ (b^(r j) - 1) * (∑ x ∈ S j, w x) + (∑ x ∈ S j, w x) :=
          Nat.add_le_add_right h _
        _ = _ := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (Nat.pow_pos hb : 1 ≤ b^(r j))]
  have h := sum_le_sum (s := U) fun v hv => Nat.mul_le_mul_right (w v) (balance v hv)
  simp only [sum_mul] at h
  rw [sum_comm, sum_comm (s := U)] at h
  refine (not_lt_of_ge h) (sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, mem_univ _⟩ ?_)
  intro j _
  change (∑ x ∈ U, (if P j x then (b^(r j) - 1) * c j else 0) * w x) <
    ∑ x ∈ U, (if x ∈ T j then c j else 0) * w x
  rw [weighted, weighted, filter_mem_eq_of_subset (rows j).2.1, mul_comm _ (c j), mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (fail j) (rows j).2.2.2.2

-- The fourth power controls k, and hence the square controls its integer square root.
private lemma base_tail (q : ℕ) (hq : 2 ≤ q) :
    ∀ᶠ k : ℕ in atTop,
      let b := ⌊(k : ℝ) ^ (1 / 3 : ℝ) / (Real.log k)^2⌋₊
      1 ≤ Nat.sqrt k ∧ q ≤ b ∧ (b : ℝ) * (Real.log k)^2 ≤ (k : ℝ) ^ (1 / 3 : ℝ) ∧
        q^4 * k < b^4 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have little := isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 12)
  have htail := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (little.bound (show (0 : ℝ) < (2 * (q : ℝ))⁻¹ by positivity))
  filter_upwards [eventually_ge_atTop 2, htail] with k hk h
  let x := (k : ℝ) ^ (1 / 3 : ℝ) / (Real.log k)^2
  let b := ⌊x⌋₊
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hl := Real.log_pos hk'
  have hl2 : 0 < (Real.log k)^2 := by positivity
  change ‖Real.log k ^ ((2 : ℕ) : ℝ)‖ ≤ (2 * (q : ℝ))⁻¹ * ‖(k : ℝ) ^ (1 / 12 : ℝ)‖ at h
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hl2, abs_of_pos (by positivity : 0 < (k : ℝ) ^ (1 / 12 : ℝ)),
    ← div_eq_inv_mul] at h
  have hh := (le_div_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mp h
  let t := (k : ℝ) ^ (1 / 4 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hk'.le (by norm_num)
  have lower : 2 * ((q : ℝ) * t) ≤ x := by
    apply (le_div_iff₀ hl2).mpr
    calc
      _ = (Real.log k)^2 * (2 * (q : ℝ)) * t := by ring
      _ ≤ (k : ℝ) ^ (1 / 12 : ℝ) * t := mul_le_mul_of_nonneg_right hh (by linarith)
      _ = _ := by
        unfold t
        rw [← Real.rpow_add hk0, show (1 / 12 : ℝ) + 1 / 4 = 1 / 3 by norm_num]
  have hqt : (q : ℝ) ≤ (q : ℝ) * t := le_mul_of_one_le_right hqpos.le ht
  have hbig : (q : ℝ) * t < b := by
    have hfloor : x < (b : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hqb : q ≤ b := by exact_mod_cast (hqt.trans hbig.le)
  refine ⟨Nat.sqrt_pos.mpr (by omega), hqb, (le_div_iff₀ hl2).mp
    (Nat.floor_le (show 0 ≤ x by unfold x; positivity)), ?_⟩
  have ht4 : t^4 = (k : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hk0.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have h4 := pow_lt_pow_left₀ hbig (by positivity) (by decide : (4 : ℕ) ≠ 0)
  rw [mul_pow, ht4] at h4
  exact_mod_cast h4

private lemma extend_power {q m a : ℕ} (hq : 1 ≤ q) (hqb : q ≤ b)
    (hm : m ≤ n) (h : q^m * a < b^m) : q^n * a < b^n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  calc
    _ = q^j * (q^m * a) := by rw [pow_add, mul_comm (q^m), mul_assoc]
    _ < q^j * b^m := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hq)
    _ ≤ b^j * b^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqb _)
    _ = _ := by rw [pow_add, mul_comm]

private lemma square_bound {q : ℕ} (h : q^4 * k < b^4) :
    q^2 * Nat.sqrt k < b^2 := by
  by_contra! he
  apply h.not_ge
  calc
    _ = (b^2)^2 := by ring
    _ ≤ (q^2 * Nat.sqrt k)^2 := Nat.pow_le_pow_left he _
    _ = q^4 * (Nat.sqrt k)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' k)

private lemma assemble (hn : 2 ≤ n) (hs : 1 ≤ Nat.sqrt k)
    (hqb : 4*n-2 ≤ b) (h4 : (4*n-2)^4 * k < b^4)
    (short : n < 4 → Schedule n k b)
    (free : ∀ i, ¬ (cycleGraph (2*n+1)).IsContained (C.labelGraph i)) :
    ∀ U : Finset (Fin N), 2 ≤ U.card → ∀ w : Fin N → ℕ, (∀ v ∈ U, 0 < w v) → Good b C U w := by
  let q := 4*n-2
  have hq : 1 ≤ q := by unfold q; omega
  have hb : 1 ≤ b := hq.trans hqb
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu w hw
    by_contra bad
    have hp : StarPrices C U w (b^n) (q^n * ∑ x ∈ U, w x) :=
      fun _ hv i hi => star_bound hn hs free bad hw hv i (mem_filter.mp hi).2
    by_cases hn4 : 4 ≤ n
    · obtain ⟨v, hv, _⟩ := one_lt_card.mp hu
      have hc := card_le_univ (active C U v)
      rw [Fintype.card_fin] at hc
      exact (extend_power hq hqb hn4 h4).not_ge
        ((many_colours hu hp hv).le.trans (Nat.mul_le_mul_left _ hc))
    have low : q^n * Nat.sqrt k < b^n := extend_power hq hqb hn (square_bound h4)
    have points : ∀ v ∈ U, b^(Nat.sqrt k) * b^n * w v <
        Nat.sqrt k * (q^n * ∑ x ∈ U, w x) := by
      intro v hv
      have hc : Nat.sqrt k < (active C U v).card :=
        lt_of_mul_lt_mul_left (low.trans (many_colours hu hp hv)) (Nat.zero_le _)
      exact point_cost hs le_rfl bad hp hv hc.le
    have sch := short (lt_of_not_ge hn4) N C free U hu (potential hb C U ih)
    obtain ⟨m, T, r, c, hm, _, rows, _, balance⟩ := sch
      (by
        intro A B cov
        rw [pow_add]
        exact mixed_cover hu hb hp points A B cov)
      (by
        rintro i X hxu hx ha hc ⟨f, hf⟩
        have hg := expand_weight bad hs hw i hb hx (Finset.Subset.refl X) hxu
          (fun v hv => by
            obtain ⟨y, hy, h⟩ := ha v hv
            exact ⟨y, hxu hy, h⟩) hc f hf
        exact (lt_irrefl _ hg))
    apply bad
    refine use_schedule hb hw T r c hm ?_ balance
    intro j
    obtain ⟨ht, htu, hr, hrs, hc, _⟩ := rows j
    exact ⟨ht, htu, hr, hrs, hc⟩

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_R3.H2 := by
  intro five seven n hn
  unfold H1 at five
  unfold H2 at seven
  filter_upwards [five, seven, base_tail (4*n-2) (by omega)] with k h5 h7 hbase
  let b := ⌊(k : ℝ) ^ (1 / 3 : ℝ) / (Real.log k)^2⌋₊
  obtain ⟨hs, hqb, hsize, h4⟩ := hbase
  have short : n < 4 → Schedule n k b := by
    intro h
    rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · exact h5
    · exact h7
  refine ⟨b, le_trans (by omega : 2 ≤ 4*n-2) hqb, hsize, ?_⟩
  intro N C free
  exact assemble hn hs hqb h4 short free

end Helpers

end OMA.R_Erdos554_erdos_554_R3_H2_R1
