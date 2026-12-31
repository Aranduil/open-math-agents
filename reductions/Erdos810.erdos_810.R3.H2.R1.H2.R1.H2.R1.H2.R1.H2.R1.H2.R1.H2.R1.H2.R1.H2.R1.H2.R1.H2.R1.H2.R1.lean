import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @surjray
/-
# Erdős 810 via signed three-step paths

Draw an edge when the two oriented squared entries sum to at least two.
The squared Frobenius norm of A Aᵀ A controls the cubic degree moment.
Turán's inequality gives an independent set. Two indices force the factor 7.
In H2 any of the six pairs of a marked forbidden rectangle may carry its
charge. Matrix entries may have either sign. Both directions preserve
the constant in the parent quartic formulation. H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- The energy is the sum of squared signed three-step path sums. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → ℝ),
    ∃ U : Finset V, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → A x y ^ 2 + A y x ^ 2 < 2) ∧
      (Fintype.card V : ℝ) ^ 4 ≤ (U.card : ℝ) ^ 3 * (Fintype.card V + 7 *
        (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2))

/-- The entries of A are indexed only by the marked cells. An offending
rectangle may use a side, either diagonal, or several of these pairs. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ q : ℕ, k ≤ q →
    let n := 2 * q
    ∃ (L : Fin n → Fin n → Fin n) (T : Finset (Fin n × Fin n)) (A : ↥T → ↥T → ℝ),
      (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j)) ∧
      0 < T.card ∧
      (∀ R ∈ (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
        (fun R => ∃ e ∈ R, ∃ f ∈ R, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
          (e.1,f.2) ∈ R ∧ (f.1,e.2) ∈ R), R ⊆ T →
        ∃ x y : ↥T, x.val ∈ R ∧ y.val ∈ R ∧ x ≠ y ∧ 2 ≤ A x y ^ 2 + A y x ^ 2) ∧
      (n : ℝ) ^ 6 * (T.card + 7 *
        (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2)) ≤ (K : ℝ) ^ 3 * (T.card : ℝ) ^ 4

variable {V : Type} [Fintype V]

/-- Cauchy on the diagonal of (A Aᵀ)² controls the cube of a row mass. -/
theorem row_cube (A : V → V → ℝ) (i : V) :
    (∑ j, A i j ^ 2) ^ 3 ≤ ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2 := by
  let r := ∑ j, A i j ^ 2
  let g (k : V) := ∑ l, A i l * A k l
  have hi : g i = r := by simp only [g,r,sq]
  have h : (∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) * A i j) = ∑ k, g k ^ 2 := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sq]
    unfold g
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hle : r ^ 2 ≤ ∑ k, g k ^ 2 := by
    rw [← hi]
    exact single_le_sum (fun k _ => sq_nonneg (g k)) (mem_univ _)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => (∑ u, (∑ v, A i v * A u v) * A u j)) (A i)
  rw [h] at hc
  have hr : 0 ≤ r := sum_nonneg fun _ _ => sq_nonneg _
  change r ^ 3 ≤ _
  rcases hr.eq_or_lt with h0 | hp
  · rw [← h0,zero_pow (by decide : 3 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ hp
  calc
    r ^ 3 * r = (r ^ 2) ^ 2 := by ring
    _ ≤ (∑ k, g k ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
    _ ≤ _ := hc

theorem turn (A : V → V → ℝ) :
    (∑ i, ∑ j, (∑ u, (∑ v, A v i * A v u) * A j u) ^ 2) = (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2) := by
  have h (i j : V) : (∑ u, (∑ v, A v i * A v u) * A j u) = (∑ u, (∑ v, A j v * A u v) * A u i) := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp_rw [h]
  exact sum_comm

theorem local_bound (d : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 2 * d ≤ a+b) :
    2 * (1 + (d : ℝ)) ^ 3 ≤ 2 + 7 * (a^3 + b^3) := by
  have t := pow_le_pow_left₀ (show 0 ≤ 2 * (d : ℝ) by positivity) h 3
  have eq := mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)
  have h1 : (1+(d : ℝ))^3 ≤ 1+7*(d : ℝ)^3 := by
    rcases d with _ | d
    · norm_num
    push_cast
    linarith only [sq_nonneg (d : ℝ),show (0:ℝ) ≤ (d : ℝ)^3 by positivity,
      show (0:ℝ) ≤ d by positivity]
  linarith only [t,eq,h1]

theorem mean_cube (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i)^3 ≤ (Fintype.card V : ℝ)^2 * ∑ i, f i ^ 3 := by
  let m := (Fintype.card V : ℝ)
  let s := ∑ i, f i
  have hm : 0 ≤ m := by unfold m; positivity
  have hs : 0 ≤ s := sum_nonneg fun i _ => hf i
  have each (i : V) : 3 * m * s^2 * f i ≤ m^3 * f i ^ 3 + 2 * s^3 := by
    linarith only [mul_nonneg (sq_nonneg (m*f i-s))
      (add_nonneg (mul_nonneg hm (hf i)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs))]
  rcases hm.eq_or_lt with eq | hp
  · have hc : Fintype.card V = 0 := by unfold m at eq; exact_mod_cast eq.symm
    let _ := Fintype.card_eq_zero_iff.mp hc
    simp
  have t := sum_le_sum (s := univ) fun i _ => each i
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at t
  change 3 * m * s ^ 2 * s ≤ m^3 * (∑ i, f i ^ 3) + m * (2*s^3) at t
  change s^3 ≤ m^2 * _
  apply le_of_mul_le_mul_left _ hp
  linarith only [t]

/-- Combine the two orientations before summing the graph degrees. -/
theorem degree_cube (A : V → V → ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ i j, G.Adj i j → 2 ≤ A i j ^ 2 + A j i ^ 2) :
    ((Fintype.card V : ℝ) + 2 * G.edgeFinset.card)^3 ≤
      (Fintype.card V : ℝ)^2 * (Fintype.card V + 7 *
        (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2)) := by
  let B := fun i j => A j i
  let f := fun i => 1 + (G.degree i : ℝ)
  have step (i : V) :
      2 * (f i)^3 ≤ 2 + 7 * ((∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2) +
        ∑ j, (∑ u, (∑ v, B i v * B u v) * B u j) ^ 2) := by
    have le : 2 * (G.degree i : ℝ) ≤ (∑ j, A i j^2) + ∑ j, B i j^2 := by
      calc
        _ = ∑ _j ∈ G.neighborFinset i, (2 : ℝ) := by
          rw [sum_const,G.card_neighborFinset_eq_degree,nsmul_eq_mul,mul_comm]
        _ ≤ ∑ j ∈ G.neighborFinset i, (A i j^2 + B i j^2) :=
          sum_le_sum fun j hj => h i j ((G.mem_neighborFinset i j).mp hj)
        _ ≤ ∑ j, (A i j^2 + B i j^2) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ = _ := sum_add_distrib
    exact (local_bound _ _ _ (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) le).trans
      (by gcongr <;> apply row_cube)
  have bound := sum_le_sum (s := univ) (fun i _ => step i)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    sum_add_distrib] at bound
  have same : (∑ i, ∑ j, (∑ u, (∑ v, B i v * B u v) * B u j) ^ 2) =
      (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2) := turn A
  rw [same] at bound
  have sz : ∑ i, f i = (Fintype.card V : ℝ) + 2 * G.edgeFinset.card := by
    simp only [f,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
      ← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]
  rw [← sz]
  exact (mean_cube f fun i => by unfold f; positivity).trans
    (mul_le_mul_of_nonneg_left (by linarith only [bound]) (sq_nonneg _))

theorem extract : H1 := by
  classical
  intro V _ A
  let G : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ 2 ≤ A x y ^ 2 + A y x ^ 2
    symm := ⟨fun x y h => ⟨Ne.symm h.1,by rw [add_comm]; exact h.2⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  obtain ⟨U,ind,sz⟩ := OMA.R_Erdos810_erdos_810_R3.independent_bound G
  refine ⟨U,fun x hx y hy ne => lt_of_not_ge fun h => ind hx hy ne ⟨ne,h⟩,?_⟩
  let m := (Fintype.card V : ℝ)
  have tm : m ^ 2 ≤ (U.card : ℝ) * (m + 2 * G.edgeFinset.card) := by
    unfold m
    exact_mod_cast sz
  have hm : 0 ≤ m := by unfold m; positivity
  rcases hm.eq_or_lt with hz | hp
  · change m^4 ≤ _ * (m + _)
    rw [← hz,zero_pow (by decide : 4 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    m ^ 4 * m ^ 2 = (m ^ 2)^3 := by ring
    _ ≤ ((U.card : ℝ) * (m + 2 * G.edgeFinset.card))^3 :=
      pow_le_pow_left₀ (sq_nonneg _) tm 3
    _ = (U.card : ℝ)^3 * (m + 2 * G.edgeFinset.card)^3 := mul_pow _ _ _
    _ ≤ (U.card : ℝ)^3 * (m^2 * (m + 7 *
        (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2))) :=
      mul_le_mul_of_nonneg_left (degree_cube A G (fun _ _ h => h.2)) (by positivity)
    _ = (U.card : ℝ)^3 * (m + 7 *
        (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2)) * m^2 := by ring

/-- One edge is enough to force this coefficient in the matrix inequality. -/
theorem sharp (c : ℝ)
    (h : ∀ A : Fin 2 → Fin 2 → ℝ,
      ∃ U : Finset (Fin 2), (∀ x ∈ U, ∀ y ∈ U, x ≠ y → A x y ^ 2 + A y x ^ 2 < 2) ∧
        (2 : ℝ) ^ 4 ≤ (U.card : ℝ) ^ 3 * (2 + c * (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2))) :
    7 ≤ c := by
  let A := fun i j : Fin 2 => if i = j then (0 : ℝ) else 1
  obtain ⟨U,ok,sz⟩ := h A
  have le : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have t := ok _ hx _ hy ne
    norm_num [A,ne,Ne.symm ne] at t
  have en : (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2) = 2 := by norm_num [Fin.sum_univ_two,A]
  rw [en] at sz
  interval_cases U.card <;> norm_num at sz
  linarith

theorem transfer {n K u : ℕ} {W C : ℝ} (pos : 0 < W)
    (e : W ^ 4 ≤ (u : ℝ) ^ 3 * C)
    (b : (n : ℝ) ^ 6 * C ≤ (K : ℝ) ^ 3 * W ^ 4) :
    n ^ 2 ≤ K * u := by
  have z : (n : ℝ) ^ 2 ≤ (K : ℝ) * u := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
    apply le_of_mul_le_mul_right _ (pow_pos pos 4)
    calc
      _ ≤ ((n : ℝ)^2)^3 * ((u : ℝ)^3 * C) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = (u : ℝ)^3 * ((n : ℝ)^6 * C) := by ring
      _ ≤ (u : ℝ)^3 * ((K : ℝ)^3 * W^4) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = ((K : ℝ)*u)^3 * W^4 := by ring
  exact_mod_cast z

theorem budget {n K u : ℕ} (h : n ^ 2 ≤ K * u) :
    (n : ℝ) ^ 6 * u ≤ (K : ℝ) ^ 3 * (u : ℝ) ^ 4 := by
  have z : (n : ℝ) ^ 2 ≤ (K : ℝ) * u := by exact_mod_cast h
  calc
    _ = ((n : ℝ)^2)^3 * u := by ring
    _ ≤ ((K : ℝ)*u)^3 * u :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) z 3) (by positivity)
    _ = _ := by ring

/-- Select uncharged indices. Every covered set loses at least one cell. -/
theorem recover {X : Type} [DecidableEq X] (take : H1) (T : Finset X) (F : Finset (Finset X))
    (A : ↥T → ↥T → ℝ)
    (cover : ∀ R ∈ F, R ⊆ T →
      ∃ x y : ↥T, x.val ∈ R ∧ y.val ∈ R ∧ x ≠ y ∧ 2 ≤ A x y ^ 2 + A y x ^ 2) :
    ∃ S : Finset X, S ⊆ T ∧ (∀ R ∈ F, ¬ R ⊆ S) ∧
      (T.card : ℝ) ^ 4 ≤ (S.card : ℝ) ^ 3 * (T.card + 7 *
        (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2)) := by
  obtain ⟨U,free,sz⟩ := take ↥T A
  let S := U.image Subtype.val
  have sub : S ⊆ T := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact e.property
  have lift (x : ↥T) (hx : x.val ∈ S) : x ∈ U := by
    obtain ⟨e,he,eq⟩ := mem_image.mp hx
    exact (Subtype.ext eq : e = x) ▸ he
  refine ⟨S,sub,?_,?_⟩
  · intro R hr rs
    obtain ⟨x,y,hx,hy,ne,le⟩ := cover R hr (Subset.trans rs sub)
    exact le.not_gt (free x (lift x (rs hx)) y (lift y (rs hy)) ne)
  · have eq : S.card = U.card := card_image_of_injective _ Subtype.val_injective
    rw [eq]
    rw [Fintype.card_coe] at sz
    exact sz

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro take ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,T,A,lr,lc,pos,cover,cost⟩ := boards q hq
  let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
    (fun R => ∃ e ∈ R, ∃ f ∈ R, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
      (e.1,f.2) ∈ R ∧ (f.1,e.2) ∈ R)
  obtain ⟨S,_,avoid,sz⟩ := recover take T F A cover
  have big : n^2 ≤ K*S.card := transfer (Nat.cast_pos.mpr pos) sz cost
  have hn : 0 < n := Nat.mul_pos (by decide) (hk.trans_le hq)
  have hs : 0 < S.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at big
    exact (Nat.pow_pos hn).not_ge big
  let w := fun i => if i ∈ S then (1 : ℝ) else 0
  obtain ⟨mass,value⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.indicator F S avoid
  refine ⟨L,w,lr,lc,fun e => by unfold w; split <;> norm_num,?_,?_⟩
  · exact lt_of_lt_of_eq (Nat.cast_pos.mpr hs) mass.symm
  change (n : ℝ)^6 * ((∑ e, w e^4) + 148/27 * ∑ R ∈ F, ∏ e ∈ R, w e)
    ≤ (K : ℝ)^3 * (∑ e, w e)^4
  rw [mass,value]
  exact budget big

/-- The parent extractor gives a set on which the zero matrix suffices. -/
theorem converse : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  rintro ⟨K,k,hK,hk,boards⟩
  refine ⟨K,k,hK,hk,?_⟩
  intro q hq
  let n := 2*q
  obtain ⟨L,w,lr,lc,hw,pos,cost⟩ := boards q hq
  let F := (powersetCard 4 (univ : Finset (Fin n × Fin n))).filter
    (fun R => ∃ e ∈ R, ∃ f ∈ R, e ≠ f ∧ L e.1 e.2 = L f.1 f.2 ∧
      (e.1,f.2) ∈ R ∧ (f.1,e.2) ∈ R)
  have four (R) (hr : R ∈ F) : R.card = 4 :=
    (mem_powersetCard.mp (mem_filter.mp hr).1).2
  obtain ⟨T,avoid,sz⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.extraction _ F four w hw
  have big : n^2 ≤ K*T.card := transfer pos sz cost
  have hn : 0 < n := Nat.mul_pos (by decide) (hk.trans_le hq)
  let A := fun _ _ : ↥T => (0 : ℝ)
  refine ⟨L,T,A,lr,lc,?_,?_,?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at big
    exact (Nat.pow_pos hn).not_ge big
  · intro R hr sub
    exact (avoid R hr sub).elim
  · have z : (∑ i, ∑ j, (∑ u, (∑ v, A i v * A u v) * A u j) ^ 2) = 0 := by simp [A]
    rw [z,mul_zero,add_zero]
    exact budget big


end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
