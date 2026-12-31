import OMAStatements.S_arxiv_1912_06302_c2
import Mathlib

namespace OMA.P_arxiv_1912_06302_c2
open OMA.S_arxiv_1912_06302_c2 Finset

section Gen
variable {n r : ℕ} (c : Fin n → Fin n → Fin r)

def Mono (X Y : Finset (Fin n)) : Prop :=
  ∃ col : Fin r, ∀ u ∈ X, ∀ v ∈ Y, u ≠ v → c u v = col

def Col (X Y : Finset (Fin n)) (col : Fin r) : Prop :=
  ∀ u ∈ X, ∀ v ∈ Y, u ≠ v ∧ c u v = col

variable {c}

lemma Mono.sub {X Y X' Y' : Finset (Fin n)} (h : Mono c X Y) (hx : X' ⊆ X) (hy : Y' ⊆ Y) :
    Mono c X' Y' := by
  obtain ⟨col, h⟩ := h
  exact ⟨col, fun u hu v hv huv => h u (hx hu) v (hy hv) huv⟩

lemma Mono.symm (hs : ∀ u v, c u v = c v u) {X Y : Finset (Fin n)} (h : Mono c X Y) :
    Mono c Y X := by
  obtain ⟨col, h⟩ := h
  exact ⟨col, fun u hu v hv huv => by rw [hs]; exact h v hv u hu (Ne.symm huv)⟩

lemma Col.mono {X Y : Finset (Fin n)} {col : Fin r} (h : Col c X Y col) : Mono c X Y :=
  ⟨col, fun u hu v hv _ => (h u hu v hv).2⟩

lemma fiber_big {α β : Type} [DecidableEq β] [Fintype β] [Nonempty β] (s : Finset α)
    (f : α → β) : ∃ b, s.card ≤ Fintype.card β * (s.filter (fun x => f x = b)).card := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (Finset.univ : Finset β)
    (fun b => (s.filter (fun x => f x = b)).card) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun x _ => by simp)]
  calc _ ≤ ∑ _b' ∈ (Finset.univ : Finset β), (s.filter (fun x => f x = b)).card :=
        Finset.sum_le_sum (fun b' _ => hb b' (Finset.mem_univ _))
    _ = _ := by simp [Finset.card_univ]

lemma br (hr : 1 ≤ r) (X Y : Finset (Fin n)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, X.card ≤ r * X'.card ∧ Y.card ≤ r ^ X.card * Y'.card ∧
      Mono c X' Y' := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨φ, hφ⟩ := fiber_big Y (fun y : Fin n => fun x : X => c x y)
  set Y' := Y.filter (fun y => (fun x : X => c x y) = φ)
  obtain ⟨col, hcol⟩ := fiber_big X
    (fun x : Fin n => if h : x ∈ X then φ ⟨x, h⟩ else (0 : Fin r))
  refine ⟨X.filter (fun x => (if h : x ∈ X then φ ⟨x, h⟩ else (0 : Fin r)) = col),
    Finset.filter_subset _ _, Y', Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · simpa using hcol
  · simpa [Fintype.card_fun] using hφ
  · refine ⟨col, fun u hu v hv _ => ?_⟩
    rw [Finset.mem_filter] at hu hv
    have h1 := congrFun hv.2 ⟨u, hu.1⟩
    simp only at h1
    rw [h1]; simpa [hu.1] using hu.2

lemma clean_many (hr : 1 ≤ r) {ι : Type} [DecidableEq ι] (I : Finset ι)
    (X : ι → Finset (Fin n)) (Y : Finset (Fin n)) :
    ∃ X' : ι → Finset (Fin n), ∃ Y' ⊆ Y,
      (∀ k ∈ I, X' k ⊆ X k ∧ (X k).card ≤ r * (X' k).card ∧ Mono c (X' k) Y') ∧
      Y.card ≤ r ^ (∑ k ∈ I, (X k).card) * Y'.card := by
  induction I using Finset.induction_on with
  | empty => exact ⟨X, Y, subset_rfl, by simp, by simp⟩
  | insert k0 I hk0 ih =>
    obtain ⟨X', Y', hY', hX', hcard⟩ := ih
    obtain ⟨X0, hX0, Y'', hY'', h1, h2, h3⟩ := br (c := c) hr (X k0) Y'
    refine ⟨fun k => if k = k0 then X0 else X' k, Y'', hY''.trans hY', ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · simp only [if_true]; exact ⟨hX0, h1, h3⟩
      · have hne : k ≠ k0 := fun e => hk0 (e ▸ hk)
        simp only [hne, if_false]
        obtain ⟨a, b, d⟩ := hX' k hk
        exact ⟨a, b, d.sub subset_rfl hY''⟩
    · rw [Finset.sum_insert hk0, pow_add]
      calc Y.card ≤ r ^ (∑ k ∈ I, (X k).card) * Y'.card := hcard
        _ ≤ r ^ (∑ k ∈ I, (X k).card) * (r ^ (X k0).card * Y''.card) :=
          Nat.mul_le_mul_left _ h2
        _ = _ := by ring

lemma chain (hr : 2 ≤ r) : ∀ (M : ℕ) (X : Finset (Fin n)), r ^ M ≤ X.card →
    ∃ P ⊆ X, P.card = M ∧ ∃ κ : Fin n → Fin r, ∀ u ∈ P, ∀ v ∈ P, u < v → c u v = κ u := by
  have : NeZero r := ⟨by omega⟩
  intro M
  induction M with
  | zero => intro X _; exact ⟨∅, Finset.empty_subset _, by simp, fun _ => 0, by simp⟩
  | succ M ih =>
    intro X hX
    have hne : X.Nonempty := by
      rw [← Finset.card_pos]; exact lt_of_lt_of_le (by positivity) hX
    set v := X.min' hne
    have hv : v ∈ X := X.min'_mem hne
    obtain ⟨col, hcol⟩ := fiber_big (X.erase v) (fun u => c v u)
    set X1 := (X.erase v).filter (fun u => c v u = col)
    have hc0 : (X.erase v).card + 1 = X.card := Finset.card_erase_add_one hv
    have hX1 : r ^ M ≤ X1.card := by
      simp only [Fintype.card_fin] at hcol
      by_contra hlt
      push Not at hlt
      have h1 : r * (X1.card + 1) ≤ r * r ^ M := Nat.mul_le_mul_left _ hlt
      rw [pow_succ] at hX
      nlinarith
    obtain ⟨P1, hP1, hP1c, κ1, hκ1⟩ := ih X1 hX1
    have hvP1 : v ∉ P1 := fun h => by
      have := hP1 h; simp [X1] at this
    refine ⟨insert v P1, ?_, ?_, fun u => if u = v then col else κ1 u, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hv
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hP1 hu))
    · rw [Finset.card_insert_of_notMem hvP1, hP1c]
    · intro u hu w hw huw
      rcases Finset.mem_insert.1 hu with rfl | hu
      · simp only [if_true]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact absurd huw (lt_irrefl _)
        · exact (Finset.mem_filter.1 (hP1 hw)).2
      · have huv : u ≠ v := fun e => hvP1 (e ▸ hu)
        simp only [huv, if_false]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exfalso
          have := X.min'_le u (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hP1 hu)))
          exact absurd huw (not_lt.2 this)
        · exact hκ1 u hu w hw huw

lemma ramsey (hr : 2 ≤ r) (hs : ∀ u v, c u v = c v u) (a : ℕ) (X : Finset (Fin n))
    (h : r ^ (r * a) ≤ X.card) : ∃ X' ⊆ X, a ≤ X'.card ∧ Mono c X' X' := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨P, hP, hPc, κ, hκ⟩ := chain (c := c) hr (r * a) X h
  obtain ⟨col, hcol⟩ := fiber_big P κ
  simp only [Fintype.card_fin, hPc] at hcol
  refine ⟨P.filter (fun x => κ x = col), (Finset.filter_subset _ _).trans hP,
    Nat.le_of_mul_le_mul_left hcol (by omega), col, ?_⟩
  intro u hu v hv huv
  rw [Finset.mem_filter] at hu hv
  rcases lt_or_gt_of_ne huv with h1 | h1
  · rw [hκ u hu.1 v hv.1 h1, hu.2]
  · rw [hs, hκ v hv.1 u hu.1 h1, hv.2]

lemma greedy {ι : Type} [DecidableEq ι] (s : ℕ) (N : ι → Finset (Fin n)) :
    ∀ I : Finset ι, (∀ k ∈ I, I.card * s ≤ (N k).card) →
    ∃ C : ι → Finset (Fin n), (∀ k ∈ I, C k ⊆ N k ∧ (C k).card = s) ∧
      ∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → Disjoint (C k) (C k') := by
  intro I
  induction I using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert k0 I hk0 ih =>
    intro h
    rw [Finset.card_insert_of_notMem hk0] at h
    obtain ⟨C, hC, hCd⟩ := ih (fun k hk => le_trans (Nat.mul_le_mul_right _ (by omega))
      (h k (Finset.mem_insert_of_mem hk)))
    set U := I.biUnion C
    have hU : U.card ≤ I.card * s := by
      calc U.card ≤ ∑ k ∈ I, (C k).card := Finset.card_biUnion_le
        _ = ∑ k ∈ I, s := Finset.sum_congr rfl (fun k hk => (hC k hk).2)
        _ = I.card * s := by simp
    have h0 := h k0 (Finset.mem_insert_self _ _)
    have hsd : s ≤ (N k0 \ U).card := by
      have := Finset.le_card_sdiff U (N k0)
      have : (I.card + 1) * s = I.card * s + s := by ring
      omega
    obtain ⟨C0, hC0, hC0c⟩ := Finset.exists_subset_card_eq hsd
    refine ⟨fun k => if k = k0 then C0 else C k, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · simp only [if_true]; exact ⟨hC0.trans Finset.sdiff_subset, hC0c⟩
      · have hne : k ≠ k0 := fun e => hk0 (e ▸ hk)
        simp only [hne, if_false]; exact hC k hk
    · have key : ∀ k ∈ I, Disjoint C0 (C k) := fun k hk => by
        refine Finset.disjoint_left.2 (fun x hx hx' => ?_)
        have := hC0 hx
        rw [Finset.mem_sdiff] at this
        exact this.2 (Finset.mem_biUnion.2 ⟨k, hk, hx'⟩)
      intro k hk k' hk' hkk'
      by_cases e1 : k = k0 <;> by_cases e2 : k' = k0
      · exact absurd (e1.trans e2.symm) hkk'
      · have hk'' : k' ∈ I := (Finset.mem_insert.1 hk').resolve_left e2
        simp only [e1, e2, if_true, if_false]; exact key k' hk''
      · have hk'' : k ∈ I := (Finset.mem_insert.1 hk).resolve_left e1
        simp only [e1, e2, if_true, if_false]; exact (key k hk'').symm
      · have h1 : k ∈ I := (Finset.mem_insert.1 hk).resolve_left e1
        have h2 : k' ∈ I := (Finset.mem_insert.1 hk').resolve_left e2
        simp only [e1, e2, if_false]; exact hCd k h1 k' h2 hkk'

lemma good {ι : Type} (𝒯 : Finset ι) (Cf : ι → Finset (Fin n)) (U : Finset (Fin n))
    (hd : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint (Cf T) (Cf T')) (hc : U.card < 𝒯.card) :
    ∃ T ∈ 𝒯, Disjoint (Cf T) U := by
  by_contra h
  push Not at h
  have h' : ∀ T ∈ 𝒯, ∃ v, v ∈ Cf T ∧ v ∈ U := fun T hT => by
    obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.1 (h T hT)
    exact ⟨v, hv1, hv2⟩
  have hpos : 0 < 𝒯.card := by omega
  obtain ⟨T0, hT0⟩ := Finset.card_pos.1 hpos
  obtain ⟨v0, -⟩ := h' T0 hT0
  have : Nonempty (Fin n) := ⟨v0⟩
  choose! g hg using h'
  have : 𝒯.card ≤ U.card := by
    refine Finset.card_le_card_of_injOn g (fun T hT => (hg T hT).2) ?_
    intro T hT T' hT' he
    by_contra hne
    exact Finset.disjoint_left.1 (hd T hT T' hT' hne) (hg T hT).1 (he ▸ (hg T' hT').1)
  omega

end Gen

section DRC
variable {n r t : ℕ} {c : Fin n → Fin n → Fin r}

variable (c) in
def Nb (col : Fin r) (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun w => ∀ u ∈ T, u ≠ w ∧ c u w = col)

lemma deg_sum (hs : ∀ u v, c u v = c v u) (col : Fin r) :
    ∑ v : Fin n, (Finset.univ.filter (fun u => u ≠ v ∧ c u v = col)).card =
      2 * edgeCount c col := by
  unfold edgeCount
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_comm, two_mul]
  have hpt : ∀ a b : Fin n, (if a ≠ b ∧ c a b = col then 1 else 0) =
      (if a < b ∧ c a b = col then 1 else 0) + (if b < a ∧ c b a = col then 1 else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp only [h.ne', ne_eq, not_false_eq_true, true_and, not_lt.2 h.le, false_and,
        if_false, h, zero_add]
      rw [hs]
  simp_rw [hpt, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

lemma drc (ht : 1 ≤ t) (hs : ∀ u v, c u v = c v u) (col : Fin r) (K K' : ℕ)
    (he : ((K' + K + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (t : ℝ)) < (edgeCount c col : ℝ)) :
    ∃ S : Finset (Fin n), K ≤ S.card ∧ ∀ T ∈ S.powersetCard t, K' ≤ (Nb c col T).card := by
  set C' := K' + K + 1 with hC'
  have hn : 1 ≤ n := by
    by_contra h0
    have h0 : n = 0 := by omega
    subst h0
    have : edgeCount c col = 0 := by unfold edgeCount; simp
    simp only [Nat.cast_zero] at he
    rw [this, Real.zero_rpow (by
      have : (1 : ℝ) / t ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (show 0 < t by omega))]; exact_mod_cast ht
      linarith)] at he
    simp at he
  set deg : Fin n → ℕ := fun v => (Finset.univ.filter (fun u => u ≠ v ∧ c u v = col)).card
  have hsum := deg_sum hs col
  -- the power mean step
  have hkey : C' ^ t * n ^ t < ∑ v, deg v ^ t := by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hpm := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Fin n)))
      (f := fun v => (deg v : ℝ)) (fun _ _ => by positivity) m
    simp only [Finset.card_univ, Fintype.card_fin] at hpm
    have hS : (∑ v, (deg v : ℝ)) = 2 * edgeCount c col := by exact_mod_cast hsum
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hrp : ((n : ℝ) ^ ((2 : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) = (n : ℝ) ^ (2 * m + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnr.le, ← Real.rpow_natCast]
      congr 1
      push_cast
      field_simp
      ring
    have h1 : (2 * C' * (n : ℝ) ^ ((2 : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) <
        (∑ v, (deg v : ℝ)) ^ (m + 1) := by
      rw [hS]
      apply pow_lt_pow_left₀ _ (by positivity) (by omega)
      push_cast at he ⊢
      linarith
    rw [mul_pow, hrp] at h1
    have h2 : (2 * (C' : ℝ)) ^ (m + 1) * (n : ℝ) ^ (m + 1) < ∑ v, (deg v : ℝ) ^ (m + 1) := by
      refine lt_of_lt_of_le ?_ hpm
      rw [lt_div_iff₀ (by positivity)]
      calc (2 * (C' : ℝ)) ^ (m + 1) * (n : ℝ) ^ (m + 1) * (n : ℝ) ^ m
          = (2 * (C' : ℝ)) ^ (m + 1) * (n : ℝ) ^ (2 * m + 1) := by ring
        _ < _ := h1
    have h3 : (C' : ℝ) ^ (m + 1) * (n : ℝ) ^ (m + 1) ≤
        (2 * (C' : ℝ)) ^ (m + 1) * (n : ℝ) ^ (m + 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity); linarith [(by positivity : (0 : ℝ) ≤ C')]
    exact_mod_cast lt_of_le_of_lt h3 h2
  -- tuples and their common neighbourhoods
  set Nx : (Fin t → Fin n) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun w => ∀ i, x i ≠ w ∧ c (x i) w = col)
  have hpi : ∀ s : Finset (Fin n),
      ((Finset.univ : Finset (Fin t → Fin n)).filter (fun x => ∀ i, x i ∈ s)).card = s.card ^ t := by
    intro s
    have : ((Finset.univ : Finset (Fin t → Fin n)).filter (fun x => ∀ i, x i ∈ s)) =
        Fintype.piFinset (fun _ => s) := by
      ext x; simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset_const]
  have h1 : ∑ x, (Nx x).card = ∑ v, deg v ^ t := by
    simp only [Nx, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← Finset.card_filter, ← hpi]
    congr 1
    ext x; simp
  -- bad t-sets
  set pcb := ((Finset.univ : Finset (Fin n)).powersetCard t).filter
    (fun T => (Nb c col T).card < K')
  set B : (Fin t → Fin n) → Finset (Finset (Fin n)) := fun x => pcb.filter (fun T => T ⊆ Nx x)
  have h2 : ∑ x, (B x).card ≤ n ^ t * K' ^ t := by
    simp only [B, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ T ∈ pcb, ∑ x : Fin t → Fin n, (if T ⊆ Nx x then 1 else 0)
        = ∑ T ∈ pcb, (Nb c col T).card ^ t := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [← Finset.card_filter, ← hpi]
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nx, Nb]
          constructor
          · intro h i u hu
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 (h hu)).2 i
            exact ⟨Ne.symm h1, by rw [hs]; exact h2⟩
          · intro h w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro i
            obtain ⟨h1, h2⟩ := h i w hw
            exact ⟨Ne.symm h1, by rw [hs]; exact h2⟩
      _ ≤ ∑ T ∈ pcb, K' ^ t := Finset.sum_le_sum (fun T hT =>
          Nat.pow_le_pow_left (Finset.mem_filter.1 hT).2.le _)
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t, K' ^ t :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = n.choose t * K' ^ t := by simp
      _ ≤ n ^ t * K' ^ t := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  have hC : K' ^ t + K ≤ C' ^ t := by
    have := pow_add_pow_le (Nat.zero_le K') (Nat.zero_le (K + 1)) (show t ≠ 0 by omega)
    have h' : K + 1 ≤ (K + 1) ^ t := Nat.le_self_pow (by omega) _
    rw [hC']
    calc K' ^ t + K ≤ K' ^ t + (K + 1) ^ t := by omega
      _ ≤ (K' + (K + 1)) ^ t := this
      _ = _ := by ring_nf
  have h3 : ∑ x : Fin t → Fin n, ((B x).card + K) < ∑ x, (Nx x).card := by
    rw [Finset.sum_add_distrib, h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul]
    calc ∑ x, (B x).card + n ^ t * K ≤ n ^ t * K' ^ t + n ^ t * K := by omega
      _ = n ^ t * (K' ^ t + K) := by ring
      _ ≤ n ^ t * C' ^ t := Nat.mul_le_mul_left _ hC
      _ < _ := by rw [mul_comm]; exact hkey
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt h3
  let pick : Finset (Fin n) → Fin n := fun T => if h : T.Nonempty then h.choose else x ⟨0, by omega⟩
  refine ⟨Nx x \ (B x).image pick, ?_, ?_⟩
  · have := Finset.le_card_sdiff ((B x).image pick) (Nx x)
    have := Finset.card_image_le (s := B x) (f := pick)
    omega
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    by_contra hlt
    push Not at hlt
    have hTB : T ∈ B x := by
      simp only [B, pcb, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨⟨Finset.subset_univ _, hT.2⟩, hlt⟩, hT.1.trans Finset.sdiff_subset⟩
    have hne : T.Nonempty := by rw [← Finset.card_pos, hT.2]; omega
    have hp : pick T ∈ T := by simp only [pick, hne, dif_pos]; exact hne.choose_spec
    have := hT.1 hp
    rw [Finset.mem_sdiff] at this
    exact this.2 (Finset.mem_image_of_mem _ hTB)

end DRC

section Build
variable {n r t : ℕ} {c : Fin n → Fin n → Fin r}

variable (c t) in
def PartsOK (j : ℕ) (W : Bool × Fin r → Finset (Fin n)) : Prop :=
  (∀ p : Bool × Fin r, j ≤ p.2.val → (W p).card = t) ∧
  (∀ m : Fin r, j ≤ m.val → Col c (W (false, m)) (W (true, m)) m) ∧
  (∀ p q : Bool × Fin r, j ≤ p.2.val → j ≤ q.2.val → p ≠ q → Disjoint (W p) (W q)) ∧
  (∀ p q : Bool × Fin r, j ≤ p.2.val → j ≤ q.2.val → Mono c (W p) (W q))

variable (c t) in
def Inv (j s : ℕ) (A : Fin r → Finset (Fin n)) (C : Fin r → Finset (Fin n) → Finset (Fin n))
    (W : Bool × Fin r → Finset (Fin n)) : Prop :=
  (∀ i : Fin r, i.val < j → s ≤ (A i).card) ∧
  (∀ i : Fin r, i.val < j → ∀ T ∈ (A i).powersetCard t, s ≤ (C i T).card) ∧
  (∀ i i' : Fin r, i.val < j → i'.val < j → i ≠ i' → Disjoint (A i) (A i')) ∧
  (∀ i i' : Fin r, i.val < j → i'.val < j → ∀ T ∈ (A i).powersetCard t,
    Disjoint (C i T) (A i')) ∧
  (∀ i : Fin r, i.val < j → ∀ T ∈ (A i).powersetCard t, ∀ T' ∈ (A i).powersetCard t,
    T ≠ T' → Disjoint (C i T) (C i T')) ∧
  (∀ i : Fin r, i.val < j → ∀ T ∈ (A i).powersetCard t, Col c T (C i T) i) ∧
  (∀ i : Fin r, ∀ p : Bool × Fin r, i.val < j → j ≤ p.2.val →
    Disjoint (A i) (W p) ∧ Mono c (A i) (W p) ∧
      ∀ T ∈ (A i).powersetCard t, Mono c (C i T) (W p)) ∧
  PartsOK t c j W

def sz (r t : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => max (r * r * sz r t j)
      (r ^ (r * (r * r * sz r t j)) *
        r ^ (r * ((r * r * sz r t j).choose t * (r * r * sz r t j))) *
        r ^ (r * (2 * r * t + t)))

lemma Col.sub {X Y X' Y' : Finset (Fin n)} {col : Fin r} (h : Col c X Y col) (hx : X' ⊆ X)
    (hy : Y' ⊆ Y) : Col c X' Y' col :=
  fun u hu v hv => h u (hx hu) v (hy hv)

lemma step (hr : 2 ≤ r) (ht : 1 ≤ t) (hs : ∀ u v, c u v = c v u) (j : ℕ) (hj : j < r)
    (A : Fin r → Finset (Fin n)) (C : Fin r → Finset (Fin n) → Finset (Fin n))
    (W : Bool × Fin r → Finset (Fin n)) (hI : Inv t c (j + 1) (sz r t (j + 1)) A C W) :
    ∃ A' C' W', Inv t c j (sz r t j) A' C' W' := by
  obtain ⟨hA, hCs, hAd, hCA, hCd, hCol, hAW, hPc, hPcol, hPd, hPm⟩ := hI
  have hr1 : 1 ≤ r := by omega
  set a := r * r * sz r t j with ha
  set M := 2 * r * t + t with hM
  have hsz1 : a ≤ sz r t (j + 1) := by simp only [sz]; exact le_max_left _ _
  have hsz2 : r ^ (r * a) * r ^ (r * (a.choose t * a)) * r ^ (r * M) ≤ sz r t (j + 1) := by
    simp only [sz]; exact le_max_right _ _
  have hpos : ∀ k, 0 < r ^ k := fun k => pow_pos (by omega) k
  set jj : Fin r := ⟨j, hj⟩ with hjj
  set I1 := (Finset.univ : Finset (Fin r)).filter (fun i => i.val < j) with hI1
  have hI1c : I1.card ≤ r := by
    calc I1.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := by simp
  have hI1m : ∀ i, i ∈ I1 ↔ i.val < j := fun i => by simp [I1]
  -- trimming
  have htrim : ∀ X : Finset (Fin n), ∃ X' ⊆ X, a ≤ X.card → X'.card = a := by
    intro X
    by_cases h : a ≤ X.card
    · obtain ⟨X', h1, h2⟩ := Finset.exists_subset_card_eq h
      exact ⟨X', h1, fun _ => h2⟩
    · exact ⟨X, subset_rfl, fun h' => absurd h' h⟩
  choose trim htrim_sub htrim_card using htrim
  have hAt : ∀ i ∈ I1, (trim (A i)).card = a := fun i hi =>
    htrim_card _ (hsz1.trans (hA i (by rw [hI1m] at hi; omega)))
  have hCt : ∀ i ∈ I1, ∀ T ∈ (A i).powersetCard t, (trim (C i T)).card = a := fun i hi T hT =>
    htrim_card _ (hsz1.trans (hCs i (by rw [hI1m] at hi; omega) T hT))
  -- Phase I: clean A jj against the lower sets
  obtain ⟨A1, Y1, hY1, hA1, hY1c⟩ := clean_many (c := c) hr1 I1 (fun i => trim (A i)) (A jj)
  set I2 := I1.sigma (fun i => (A1 i).powersetCard t) with hI2
  have hI2m : ∀ p ∈ I2, p.1 ∈ I1 ∧ p.2 ∈ (A p.1).powersetCard t := by
    intro p hp
    rw [Finset.mem_sigma] at hp
    refine ⟨hp.1, ?_⟩
    have := hp.2
    rw [Finset.mem_powersetCard] at this ⊢
    exact ⟨this.1.trans ((hA1 p.1 hp.1).1.trans (htrim_sub _)), this.2⟩
  obtain ⟨C1, Y2, hY2, hC1, hY2c⟩ :=
    clean_many (c := c) hr1 I2 (fun p => trim (C p.1 p.2)) Y1
  have hS1 : ∑ i ∈ I1, (trim (A i)).card ≤ r * a := by
    rw [Finset.sum_congr rfl hAt, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hI1c
  have hA1le : ∀ i ∈ I1, (A1 i).card ≤ a := fun i hi =>
    (Finset.card_le_card (hA1 i hi).1).trans (hAt i hi).le
  have hS2 : ∑ p ∈ I2, (trim (C p.1 p.2)).card ≤ r * (a.choose t * a) := by
    rw [Finset.sum_congr rfl (fun p hp => hCt p.1 (hI2m p hp).1 p.2 (hI2m p hp).2),
      Finset.sum_const, smul_eq_mul, hI2, Finset.card_sigma]
    calc (∑ i ∈ I1, ((A1 i).powersetCard t).card) * a ≤ (∑ i ∈ I1, a.choose t) * a := by
          apply Nat.mul_le_mul_right
          refine Finset.sum_le_sum (fun i hi => ?_)
          rw [Finset.card_powersetCard]
          exact Nat.choose_le_choose _ (hA1le i hi)
      _ = I1.card * (a.choose t * a) := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hI1c
  have hY2big : r ^ (r * M) ≤ Y2.card := by
    have h1 : (A jj).card ≤ r ^ (r * a) * r ^ (r * (a.choose t * a)) * Y2.card := by
      calc (A jj).card ≤ r ^ (∑ i ∈ I1, (trim (A i)).card) * Y1.card := hY1c
        _ ≤ r ^ (r * a) * (r ^ (∑ p ∈ I2, (trim (C p.1 p.2)).card) * Y2.card) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hS1) hY2c
        _ ≤ r ^ (r * a) * (r ^ (r * (a.choose t * a)) * Y2.card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hS2))
        _ = _ := by ring
    have h2 := hsz2.trans ((hA jj (by simp [jj])).trans h1)
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (hpos _) (hpos _))
  obtain ⟨Y3, hY3, hY3c, hY3m⟩ := ramsey hr hs M Y2 hY2big
  -- choose D among many t-subsets of Y3
  obtain ⟨T0, hT0, hT0c⟩ := Finset.exists_subset_card_eq (show t - 1 ≤ Y3.card by
    rw [hM] at hY3c; omega)
  set 𝒯 := (Y3 \ T0).image (fun x => insert x T0) with h𝒯
  have hY3A : Y3 ⊆ A jj := hY3.trans (hY2.trans hY1)
  have h𝒯m : ∀ T ∈ 𝒯, T ∈ (A jj).powersetCard t ∧ T ⊆ Y3 := by
    intro T hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hT
    rw [Finset.mem_sdiff] at hx
    have hsub : insert x T0 ⊆ Y3 := Finset.insert_subset hx.1 hT0
    refine ⟨Finset.mem_powersetCard.2 ⟨hsub.trans hY3A, ?_⟩, hsub⟩
    rw [Finset.card_insert_of_notMem hx.2, hT0c]; omega
  have h𝒯c : 𝒯.card = (Y3 \ T0).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hx hy
    have hxy' : insert x T0 = insert y T0 := hxy
    have : x ∈ insert y T0 := hxy' ▸ Finset.mem_insert_self x T0
    rcases Finset.mem_insert.1 this with h | h
    · exact h
    · exact absurd h hx.2
  set U := ((Finset.univ : Finset (Bool × Fin r)).filter (fun p => j + 1 ≤ p.2.val)).biUnion W
    with hU
  have hUc : U.card ≤ 2 * r * t := by
    calc U.card ≤ ∑ p ∈ (Finset.univ : Finset (Bool × Fin r)).filter
          (fun p => j + 1 ≤ p.2.val), (W p).card := Finset.card_biUnion_le
      _ = ∑ p ∈ (Finset.univ : Finset (Bool × Fin r)).filter
          (fun p => j + 1 ≤ p.2.val), t :=
          Finset.sum_congr rfl (fun p hp => hPc p (Finset.mem_filter.1 hp).2)
      _ ≤ ∑ p : Bool × Fin r, t := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * r * t := by simp [Finset.card_univ]
  have hlt : U.card < 𝒯.card := by
    rw [h𝒯c]
    have := Finset.le_card_sdiff T0 Y3
    rw [hM] at hY3c
    omega
  have hjlt : jj.val < j + 1 := by simp [jj]
  obtain ⟨D, hD𝒯, hDU⟩ := good 𝒯 (C jj) U (fun T hT T' hT' hne =>
    hCd jj hjlt T (h𝒯m T hT).1 T' (h𝒯m T' hT').1 hne) hlt
  obtain ⟨hDA, hDY3⟩ := h𝒯m D hD𝒯
  have hDc : D.card = t := (Finset.mem_powersetCard.1 hDA).2
  -- Phase II: clean F0 against the lower sets
  obtain ⟨A2, Z1, hZ1, hA2, hZ1c⟩ := clean_many (c := c) hr1 I1 A1 (C jj D)
  set I3 := I1.sigma (fun i => (A2 i).powersetCard t) with hI3
  have hI3m : ∀ p ∈ I3, p ∈ I2 := by
    intro p hp
    rw [Finset.mem_sigma] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have := hp.2
    rw [Finset.mem_powersetCard] at this ⊢
    exact ⟨this.1.trans (hA2 p.1 hp.1).1, this.2⟩
  obtain ⟨C2, Z2, hZ2, hC2, hZ2c⟩ := clean_many (c := c) hr1 I3 C1 Z1
  have hS3 : ∑ i ∈ I1, (A1 i).card ≤ r * a := by
    calc ∑ i ∈ I1, (A1 i).card ≤ ∑ i ∈ I1, a := Finset.sum_le_sum hA1le
      _ = I1.card * a := by simp
      _ ≤ r * a := Nat.mul_le_mul_right _ hI1c
  have hC1le : ∀ p ∈ I2, (C1 p).card ≤ a := fun p hp =>
    (Finset.card_le_card (hC1 p hp).1).trans (hCt p.1 (hI2m p hp).1 p.2 (hI2m p hp).2).le
  have hS4 : ∑ p ∈ I3, (C1 p).card ≤ r * (a.choose t * a) := by
    calc ∑ p ∈ I3, (C1 p).card ≤ ∑ p ∈ I3, a := Finset.sum_le_sum (fun p hp => hC1le p (hI3m p hp))
      _ = I3.card * a := by simp
      _ ≤ (∑ i ∈ I1, a.choose t) * a := by
          rw [hI3, Finset.card_sigma]
          apply Nat.mul_le_mul_right
          refine Finset.sum_le_sum (fun i hi => ?_)
          rw [Finset.card_powersetCard]
          exact Nat.choose_le_choose _ ((Finset.card_le_card (hA2 i hi).1).trans (hA1le i hi))
      _ = I1.card * (a.choose t * a) := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hI1c
  have hZ2big : r ^ (r * M) ≤ Z2.card := by
    have h1 : (C jj D).card ≤ r ^ (r * a) * r ^ (r * (a.choose t * a)) * Z2.card := by
      calc (C jj D).card ≤ r ^ (∑ i ∈ I1, (A1 i).card) * Z1.card := hZ1c
        _ ≤ r ^ (r * a) * (r ^ (∑ p ∈ I3, (C1 p).card) * Z2.card) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hS3) hZ2c
        _ ≤ r ^ (r * a) * (r ^ (r * (a.choose t * a)) * Z2.card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hS4))
        _ = _ := by ring
    have h2 := hsz2.trans ((hCs jj hjlt D hDA).trans h1)
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (hpos _) (hpos _))
  obtain ⟨Z3, hZ3, hZ3c, hZ3m⟩ := ramsey hr hs t Z2
    ((Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by rw [hM]; omega))).trans hZ2big)
  obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq hZ3c
  have hFC : F ⊆ C jj D := hF.trans (hZ3.trans (hZ2.trans hZ1))
  -- facts on the two new parts
  set N : Bool → Finset (Fin n) := fun b => if b then F else D with hN
  have hNc : ∀ b, (N b).card = t := fun b => by cases b <;> simp [N, hFc, hDc]
  have hDAj : D ⊆ A jj := (Finset.mem_powersetCard.1 hDA).1
  have hNold : ∀ b, ∀ q : Bool × Fin r, j + 1 ≤ q.2.val →
      Disjoint (N b) (W q) ∧ Mono c (N b) (W q) := by
    intro b q hq
    obtain ⟨h1, h2, h3⟩ := hAW jj q hjlt hq
    cases b
    · exact ⟨Finset.disjoint_of_subset_left hDAj h1, h2.sub hDAj subset_rfl⟩
    · refine ⟨Finset.disjoint_of_subset_left hFC ?_, (h3 D hDA).sub hFC subset_rfl⟩
      refine Finset.disjoint_of_subset_right ?_ hDU
      intro x hx
      exact Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, hx⟩
  have hDF : Disjoint D F :=
    Finset.disjoint_of_subset_right hFC (Finset.disjoint_of_subset_left hDAj
      (hCA jj jj hjlt hjlt D hDA).symm)
  have hColDF : Col c D F jj := (hCol jj hjlt D hDA).sub subset_rfl hFC
  have hNself : ∀ b b', Mono c (N b) (N b') := by
    intro b b'
    cases b <;> cases b'
    · exact hY3m.sub hDY3 hDY3
    · exact hColDF.mono
    · exact hColDF.mono.symm hs
    · exact hZ3m.sub hF hF
  have hNdisj : ∀ b b', b ≠ b' → Disjoint (N b) (N b') := by
    intro b b' h
    cases b <;> cases b'
    · exact absurd rfl h
    · exact hDF
    · exact hDF.symm
    · exact absurd rfl h
  -- the new configuration
  refine ⟨A2, fun i T => C2 ⟨i, T⟩, fun p => if p.2 = jj then N p.1 else W p, ?_⟩
  have hI1' : ∀ i : Fin r, i.val < j → i ∈ I1 := fun i hi => (hI1m i).2 hi
  have hA2sub : ∀ i : Fin r, i.val < j → A2 i ⊆ A i := fun i hi =>
    (hA2 i (hI1' i hi)).1.trans ((hA1 i (hI1' i hi)).1.trans (htrim_sub _))
  have hT3 : ∀ i : Fin r, i.val < j → ∀ T ∈ (A2 i).powersetCard t,
      (⟨i, T⟩ : Σ _ : Fin r, Finset (Fin n)) ∈ I3 := fun i hi T hT =>
    Finset.mem_sigma.2 ⟨hI1' i hi, hT⟩
  have hTA : ∀ i : Fin r, i.val < j → ∀ T ∈ (A2 i).powersetCard t, T ∈ (A i).powersetCard t :=
    fun i hi T hT => (hI2m _ (hI3m _ (hT3 i hi T hT))).2
  have hC2sub : ∀ i : Fin r, i.val < j → ∀ T ∈ (A2 i).powersetCard t, C2 ⟨i, T⟩ ⊆ C i T :=
    fun i hi T hT => (hC2 _ (hT3 i hi T hT)).1.trans ((hC1 _ (hI3m _ (hT3 i hi T hT))).1.trans
      (htrim_sub _))
  have hrr : 0 < r * r := Nat.mul_pos (by omega) (by omega)
  have hpart : ∀ p : Bool × Fin r, j ≤ p.2.val → p.2 ≠ jj → j + 1 ≤ p.2.val := by
    intro p hp hne
    rcases Nat.lt_or_eq_of_le hp with h | h
    · exact h
    · exact absurd (Fin.ext h.symm) hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := (hA1 i (hI1' i hi)).2.1
    have h2 := (hA2 i (hI1' i hi)).2.1
    rw [hAt i (hI1' i hi)] at h1
    refine Nat.le_of_mul_le_mul_left ?_ hrr
    calc r * r * sz r t j = a := rfl
      _ ≤ r * (A1 i).card := h1
      _ ≤ r * (r * (A2 i).card) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  · intro i hi T hT
    have h1 := (hC1 _ (hI3m _ (hT3 i hi T hT))).2.1
    have h2 := (hC2 _ (hT3 i hi T hT)).2.1
    rw [hCt i (hI1' i hi) T (hTA i hi T hT)] at h1
    refine Nat.le_of_mul_le_mul_left ?_ hrr
    calc r * r * sz r t j = a := rfl
      _ ≤ r * (C1 ⟨i, T⟩).card := h1
      _ ≤ r * (r * (C2 ⟨i, T⟩).card) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  · intro i i' hi hi' hne
    exact Finset.disjoint_of_subset_left (hA2sub i hi) (Finset.disjoint_of_subset_right
      (hA2sub i' hi') (hAd i i' (by omega) (by omega) hne))
  · intro i i' hi hi' T hT
    exact Finset.disjoint_of_subset_left (hC2sub i hi T hT) (Finset.disjoint_of_subset_right
      (hA2sub i' hi') (hCA i i' (by omega) (by omega) T (hTA i hi T hT)))
  · intro i hi T hT T' hT' hne
    exact Finset.disjoint_of_subset_left (hC2sub i hi T hT) (Finset.disjoint_of_subset_right
      (hC2sub i hi T' hT') (hCd i (by omega) T (hTA i hi T hT) T' (hTA i hi T' hT') hne))
  · intro i hi T hT
    exact (hCol i (by omega) T (hTA i hi T hT)).sub subset_rfl (hC2sub i hi T hT)
  · intro i p hi hp
    have hij : i ≠ jj := fun e => by rw [e] at hi; simp [jj] at hi
    by_cases hpj : p.2 = jj
    · simp only [hpj, if_true]
      have hDsub : D ⊆ Y1 := hDY3.trans (hY3.trans hY2)
      have hFsub : F ⊆ Z2 := hF.trans hZ3
      refine ⟨?_, ?_, ?_⟩
      · cases p.1
        · exact Finset.disjoint_of_subset_left (hA2sub i hi) (Finset.disjoint_of_subset_right
            hDAj (hAd i jj (by omega) hjlt hij))
        · exact Finset.disjoint_of_subset_left (hA2sub i hi) (Finset.disjoint_of_subset_right
            hFC (hCA jj i hjlt (by omega) D hDA).symm)
      · cases p.1
        · exact ((hA1 i (hI1' i hi)).2.2.sub (hA2 i (hI1' i hi)).1 hDsub)
        · exact ((hA2 i (hI1' i hi)).2.2.sub subset_rfl (hFsub.trans hZ2))
      · intro T hT
        cases p.1
        · exact (hC1 _ (hI3m _ (hT3 i hi T hT))).2.2.sub (hC2 _ (hT3 i hi T hT)).1
            (hDY3.trans hY3)
        · exact (hC2 _ (hT3 i hi T hT)).2.2.sub subset_rfl hFsub
    · simp only [hpj, if_false]
      have hp' := hpart p hp hpj
      obtain ⟨h1, h2, h3⟩ := hAW i p (by omega) hp'
      exact ⟨Finset.disjoint_of_subset_left (hA2sub i hi) h1, h2.sub (hA2sub i hi) subset_rfl,
        fun T hT => (h3 T (hTA i hi T hT)).sub (hC2sub i hi T hT) subset_rfl⟩
  · intro p hp
    by_cases hpj : p.2 = jj
    · simp only [hpj, if_true]; exact hNc _
    · simp only [hpj, if_false]; exact hPc p (hpart p hp hpj)
  · intro m hm
    by_cases hmj : m = jj
    · subst hmj; simp only [if_true]; exact hColDF
    · simp only [hmj, if_false]; exact hPcol m (hpart (false, m) hm hmj)
  · intro p q hp hq hpq
    by_cases hpj : p.2 = jj <;> by_cases hqj : q.2 = jj
    · simp only [hpj, hqj, if_true]
      exact hNdisj _ _ (fun e => hpq (Prod.ext e (hpj.trans hqj.symm)))
    · simp only [hpj, hqj, if_true, if_false]
      exact (hNold p.1 q (hpart q hq hqj)).1
    · simp only [hpj, hqj, if_true, if_false]
      exact (hNold q.1 p (hpart p hp hpj)).1.symm
    · simp only [hpj, hqj, if_false]
      exact hPd p q (hpart p hp hpj) (hpart q hq hqj) hpq
  · intro p q hp hq
    by_cases hpj : p.2 = jj <;> by_cases hqj : q.2 = jj
    · simp only [hpj, hqj, if_true]; exact hNself _ _
    · simp only [hpj, hqj, if_true, if_false]
      exact (hNold p.1 q (hpart q hq hqj)).2
    · simp only [hpj, hqj, if_true, if_false]
      exact (hNold q.1 p (hpart p hp hpj)).2.symm hs
    · simp only [hpj, hqj, if_false]
      exact hPm p q (hpart p hp hpj) (hpart q hq hqj)

end Build

section Finish
variable {n r t : ℕ} {c : Fin n → Fin n → Fin r}

lemma down (hr : 2 ≤ r) (ht : 1 ≤ t) (hs : ∀ u v, c u v = c v u) : ∀ j, j ≤ r →
    ∀ (A : Fin r → Finset (Fin n)) (C : Fin r → Finset (Fin n) → Finset (Fin n))
      (W : Bool × Fin r → Finset (Fin n)), Inv t c j (sz r t j) A C W →
      ∃ W', PartsOK t c 0 W' := by
  intro j
  induction j with
  | zero =>
    intro _ A C W h
    obtain ⟨-, -, -, -, -, -, -, hP⟩ := h
    exact ⟨W, hP⟩
  | succ j ih =>
    intro hj A C W h
    obtain ⟨A', C', W', h'⟩ := step hr ht hs j (by omega) A C W h
    exact ih (by omega) A' C' W' h'

lemma extract (ht : 1 ≤ t) (W : Bool × Fin r → Finset (Fin n)) (h : PartsOK t c 0 W) :
    ∃ S : Finset (Fin n), Mem r t (fun a b : S => c a b) := by
  classical
  obtain ⟨hc, hcol, hd, hm⟩ := h
  let AllCol : Finset (Bool × Fin r) → Prop := fun J =>
    ∀ col : Fin r, ∃ u ∈ J.biUnion W, ∃ v ∈ J.biUnion W, u ≠ v ∧ c u v = col
  have huniv : AllCol Finset.univ := by
    intro col
    have h1 : (W (false, col)).Nonempty := by
      rw [← Finset.card_pos, hc _ (Nat.zero_le _)]; omega
    have h2 : (W (true, col)).Nonempty := by
      rw [← Finset.card_pos, hc _ (Nat.zero_le _)]; omega
    obtain ⟨u, hu⟩ := h1
    obtain ⟨v, hv⟩ := h2
    have := hcol col (Nat.zero_le _) u hu v hv
    exact ⟨u, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hu⟩, v,
      Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hv⟩, this⟩
  obtain ⟨J, hJ, hJmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Bool × Fin r)).powerset.filter AllCol) Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, huniv⟩⟩
  have hJA : AllCol J := (Finset.mem_filter.1 hJ).2
  have hmin : ∀ q ∈ J, ¬ AllCol (J.erase q) := by
    intro q hq hA
    have := hJmin (J.erase q) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.subset_univ _), hA⟩)
    have h2 := Finset.card_erase_lt_of_mem hq
    omega
  set S := J.biUnion W with hS
  let e : Fin J.card ≃ J := J.equivFin.symm
  let P : Fin J.card → Finset S := fun i => (W (e i).1).subtype (· ∈ S)
  have hmemP : ∀ i (x : S), x ∈ P i ↔ (x : Fin n) ∈ W (e i).1 := fun i x => by
    simp [P, Finset.mem_subtype]
  have hWS : ∀ q ∈ J, W q ⊆ S := fun q hq x hx => Finset.mem_biUnion.2 ⟨q, hq, hx⟩
  refine ⟨S, J.card, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [P, Finset.card_subtype]
    rw [Finset.filter_true_of_mem (fun x hx => hWS _ (e i).2 hx)]
    exact hc _ (Nat.zero_le _)
  · intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    have hdis := hd _ _ (Nat.zero_le _) (Nat.zero_le _) hne
    refine Finset.disjoint_left.2 (fun x hx hx' => ?_)
    rw [hmemP] at hx hx'
    exact Finset.disjoint_left.1 hdis hx hx'
  · intro w
    obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.1 w.2
    refine ⟨e.symm ⟨q, hq⟩, ?_⟩
    rw [hmemP]; simpa using hwq
  · intro i j
    obtain ⟨col, hcol'⟩ := hm (e i).1 (e j).1 (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨col, fun u hu v hv huv => ?_⟩
    rw [hmemP] at hu hv
    exact hcol' u hu v hv (fun h => huv (Subtype.ext h))
  · intro col
    obtain ⟨u, hu, v, hv, huv, hc'⟩ := hJA col
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, fun h => huv (congrArg Subtype.val h), hc'⟩
  · intro i
    have := hmin (e i).1 (e i).2
    simp only [AllCol, not_forall, not_exists, not_and] at this
    obtain ⟨col, hcol'⟩ := this
    refine ⟨col, fun u v hu hv huv => ?_⟩
    rw [hmemP] at hu hv
    have hmem : ∀ x : S, (x : Fin n) ∉ W (e i).1 → (x : Fin n) ∈ (J.erase (e i).1).biUnion W := by
      intro x hx
      obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.1 x.2
      refine Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨fun h => hx (h ▸ hxq), hq⟩, hxq⟩
    exact hcol' u (hmem u hu) v (hmem v hv) (fun h => huv (Subtype.ext h))

lemma sol : type_of% @OMA.S_arxiv_1912_06302_c2.main := by
  intro r t hr ht
  set s := sz r t r
  set K := r * s with hK
  set K' := r * s + s.choose t * s with hK'
  refine ⟨((K' + K + 1 : ℕ) : ℝ), by positivity, 0, fun n _ c hs he => ?_⟩
  have hS : ∀ col : Fin r, ∃ S : Finset (Fin n), K ≤ S.card ∧
      ∀ T ∈ S.powersetCard t, K' ≤ (Nb c col T).card := fun col =>
    drc ht hs col K K' (he col)
  choose S hSc hSN using hS
  obtain ⟨A, hA, hAd⟩ := greedy s S Finset.univ (fun i _ => by
    simpa [K] using hSc i)
  set UA := (Finset.univ : Finset (Fin r)).biUnion A with hUA
  have hUAc : UA.card ≤ r * s := by
    calc UA.card ≤ ∑ i : Fin r, (A i).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin r, s := Finset.sum_congr rfl (fun i _ => (hA i (Finset.mem_univ _)).2)
      _ = r * s := by simp
  have hC : ∀ col : Fin r, ∃ Cf : Finset (Fin n) → Finset (Fin n),
      (∀ T ∈ (A col).powersetCard t, Cf T ⊆ Nb c col T \ UA ∧ (Cf T).card = s) ∧
      ∀ T ∈ (A col).powersetCard t, ∀ T' ∈ (A col).powersetCard t, T ≠ T' →
        Disjoint (Cf T) (Cf T') := by
    intro col
    refine greedy s (fun T => Nb c col T \ UA) ((A col).powersetCard t) (fun T hT => ?_)
    rw [Finset.card_powersetCard, (hA col (Finset.mem_univ _)).2]
    have hT' : T ∈ (S col).powersetCard t := by
      rw [Finset.mem_powersetCard] at hT ⊢
      exact ⟨hT.1.trans (hA col (Finset.mem_univ _)).1, hT.2⟩
    have h1 := hSN col T hT'
    have h2 := Finset.le_card_sdiff UA (Nb c col T)
    simp only [hK'] at h1
    omega
  choose Cf hCf hCfd using hC
  have hInv : Inv t c r s A Cf (fun _ => ∅) := by
    refine ⟨fun i _ => (hA i (Finset.mem_univ _)).2.ge, fun i _ T hT => (hCf i T hT).2.ge,
      fun i i' _ _ hne => hAd i (Finset.mem_univ _) i' (Finset.mem_univ _) hne, ?_,
      fun i _ T hT T' hT' hne => hCfd i T hT T' hT' hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i i' _ _ T hT
      refine Finset.disjoint_left.2 (fun x hx hx' => ?_)
      have := (hCf i T hT).1 hx
      rw [Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_biUnion.2 ⟨i', Finset.mem_univ _, hx'⟩)
    · intro i _ T hT u hu v hv
      have := (Finset.mem_sdiff.1 ((hCf i T hT).1 hv)).1
      simp only [Nb, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this u hu
    · intro i p hi hp; exact absurd p.2.isLt (by omega)
    · intro p hp; exact absurd p.2.isLt (by omega)
    · intro m hm; exact absurd m.isLt (by omega)
    · intro p q hp; exact absurd p.2.isLt (by omega)
    · intro p q hp; exact absurd p.2.isLt (by omega)
  obtain ⟨W', hW'⟩ := down hr ht hs r le_rfl A Cf (fun _ => ∅) hInv
  exact extract ht W' hW'

end Finish

end OMA.P_arxiv_1912_06302_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06302_c2.main := OMA.P_arxiv_1912_06302_c2.sol
