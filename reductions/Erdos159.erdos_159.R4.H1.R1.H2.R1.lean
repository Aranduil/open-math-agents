import OMAReductions.R_Erdos159_erdos_159_R4_H1_R1

/-!
# Sparse sets and affine polarity models for the dyadic step of Erdős 159
Credit: @Jinxboy

The first hypothesis asks for a sparse induced set or an approximate model on
a subset at a power-saving scale. The second is a finite geometry question.
Its samples must avoid host edges, but may contain exceptional edges of G.
Counting both orientations lets us handle arbitrary errors, without independence
assumptions on those errors. Neither hypothesis is asserted here.
-/

namespace OMA.R_Erdos159_erdos_159_R4_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- Structural alternative. In the first case the set has at least twice the
requested size. In the second case E contains the ordered edges of the selected
set which violate the affine polarity equation. The field may vary with G. -/
def H1 : Prop :=
  ∃ (c : ℝ), 0 < c ∧ c < 1 ∧ ∃ (C : ℝ), 0 < C ∧
    ∀ k : ℕ, 2 ≤ k →
    ∃ N : ℕ, (N : ℝ) ≤ C * ((2 ^ k : ℕ) : ℝ) ^ (2 - c) ∧
    ∀ G : SimpleGraph (Fin N), ¬ (cycleGraph 4).IsContained G →
    (∃ (S : Finset (Fin N)) (j : ℕ), 2 * 2 ^ k ≤ #S ∧
      j ^ 2 * (2 ^ k - 1) + (∑ v ∈ S, #(S.filter (G.Adj v))) < j * #S) ∨
    (∃ (S : Finset (Fin N)) (F : Type) (_fld : Field F) (_ft : Fintype F)
       (x u : Fin N → F) (r : ℕ) (E : Finset (Fin N × Fin N)),
       Fintype.card F ≤ r ^ 2 ∧
       (∀ v ∈ S, x v * x v ≠ u v + u v) ∧
       (∀ v ∈ S, ∀ w ∈ S, x v = x w → u v = u w → v = w) ∧
       (∀ v ∈ S, ∀ w ∈ S, G.Adj v w → x v * x w ≠ u v + u w → (v,w) ∈ E) ∧
       (∀ e ∈ E, e.1 ≠ e.2) ∧
       2 * (2 ^ k - 1) * (48 * r * #S + 288 * #E) < #S ^ 2)

/-- Sampling in a classical affine polarity graph. A multiset of samples with
one-point probability at least 1/(48r) and pair probability at most 144 times
the square of the minimum one-point probability suffices. No Ramsey premise. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset (Fin N)) (F : Type) (_fld : Field F) (_ft : Fintype F)
    (x u : Fin N → F) (r : ℕ),
    Fintype.card F ≤ r ^ 2 →
    (∀ v ∈ S, x v * x v ≠ u v + u v) →
    (∀ v ∈ S, ∀ w ∈ S, x v = x w → u v = u w → v = w) →
    ∃ (t D B : ℕ) (A : Fin t → Finset (Fin N)),
      0 < D ∧ t ≤ 48 * r * D ∧ B * t ≤ 144 * D ^ 2 ∧
      #S * D ≤ ∑ i, #(A i) ∧
      (∀ i, A i ⊆ S) ∧
      (∀ i, ∀ v ∈ A i, ∀ w ∈ A i, v ≠ w → x v * x w ≠ u v + u w) ∧
      (∀ v w : Fin N, v ≠ w → #{i | v ∈ A i ∧ w ∈ A i} ≤ B)

section Counting

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

lemma mass_mono {T S : Finset V} (h : T ⊆ S) : (∑ u ∈ T, #(T.filter (G.Adj u))) ≤ (∑ u ∈ S, #(S.filter (G.Adj u))) := by
  exact le_trans (sum_le_sum fun v _ => card_le_card (filter_subset_filter (G.Adj v) h))
    (sum_le_sum_of_subset h)

/-- Delete a vertex of large degree or keep one vertex and delete its neighbours. -/
theorem peel (S : Finset V) (k : ℕ) :
    ∃ J : Finset V, J ⊆ S ∧ G.IsIndepSet (J : Set V) ∧
      k * #S ≤ k ^ 2 * #J + (∑ u ∈ S, #(S.filter (G.Adj u))) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hem | ⟨v,hv⟩
    · subst S
      exact ⟨∅, by simp, by simp [isIndepSet_iff], by simp⟩
    by_cases hd : k ≤ #(S.filter (G.Adj v))
    · obtain ⟨J,hJ,hI,h⟩ := ih (S.erase v) (erase_ssubset hv)
      refine ⟨J, hJ.trans (erase_subset v S), hI, ?_⟩
      have hm : (∑ u ∈ S.erase v, #((S.erase v).filter (G.Adj u))) + k ≤ (∑ u ∈ S, #(S.filter (G.Adj u))) := by
        rw [← sum_erase_add _ _ hv]
        exact Nat.add_le_add
          (sum_le_sum fun u _ => card_le_card
            (filter_subset_filter (G.Adj u) (erase_subset v S))) hd
      have hc := congrArg (k * ·) (card_erase_add_one hv)
      rw [mul_add, mul_one] at hc
      omega
    · let T := S \ insert v (S.filter (G.Adj v))
      have hT : T ⊆ S := sdiff_subset
      have hvT : v ∉ T := by simp [T]
      have hlt : T ⊂ S := ⟨hT, fun hs => hvT (hs hv)⟩
      obtain ⟨J,hJ,hI,h⟩ := ih T hlt
      have hvJ : v ∉ J := fun h' => hvT (hJ h')
      have dis : ∀ w ∈ J, ¬ G.Adj v w := by
        intro w hw h_adj
        have hwt := hJ hw
        exact (mem_sdiff.mp hwt).2 (mem_insert_of_mem
          (mem_filter.mpr ⟨hT hwt,h_adj⟩))
      refine ⟨insert v J, insert_subset hv (hJ.trans hT), ?_, ?_⟩
      · rw [isIndepSet_iff] at hI ⊢
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | haJ
        · rcases mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact dis _ hb
        · rcases mem_insert.mp hb with rfl | hb
          · exact fun h' => dis _ haJ h'.symm
          · exact hI haJ hb hab
      · have hc : #S ≤ #T + k := by
          have hs : S ⊆ T ∪ insert v (S.filter (G.Adj v)) := by
            intro u hu
            by_cases he : u ∈ insert v (S.filter (G.Adj v))
            · exact mem_union_right _ he
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hu, he⟩)
          exact le_trans (card_le_card hs) (le_trans (card_union_le _ _)
            (Nat.add_le_add_left (le_trans (card_insert_le _ _) (by omega)) _))
        rw [card_insert_of_notMem hvJ]
        have hm := mass_mono G hT
        have hh := Nat.mul_le_mul_left k hc
        rw [mul_add] at hh
        rw [mul_add, mul_one, pow_two]
        rw [pow_two] at h
        omega

variable [DecidableEq V] [Fintype V] {ι : Type*} [Fintype ι]

/-- A finite family of samples with bounded exceptional pair multiplicities.
The pair set E is ordered. Both orientations of each relevant edge must be covered.
The parameter k controls the tradeoff between multiplicity and losses. -/
theorem cover_bound (A : ι → Finset V) (E : Finset (V × V)) (M D B k : ℕ)
    (count : M * D ≤ ∑ i, #(A i))
    (support : ∀ i v w, v ∈ A i → w ∈ A i → G.Adj v w → (v,w) ∈ E)
    (overlap : ∀ e ∈ E, #{i | e.1 ∈ A i ∧ e.2 ∈ A i} ≤ B) :
    k * (M * D) ≤
      Fintype.card ι * (k ^ 2 * G.indepNum) + #E * B := by
  classical
  have charge (i : ι) : (∑ u ∈ A i, #((A i).filter (G.Adj u))) ≤ #(E.filter (fun e => e.1 ∈ A i ∧ e.2 ∈ A i)) := by
    have he : ((A i ×ˢ A i).filter (fun e => G.Adj e.1 e.2)) ⊆
        E.filter (fun e => e.1 ∈ A i ∧ e.2 ∈ A i) := by
      rintro ⟨v,w⟩ hp
      obtain ⟨hvw,h⟩ := mem_filter.mp hp
      obtain ⟨hv,hw⟩ := mem_product.mp hvw
      exact mem_filter.mpr ⟨support i v w hv hw h,hv,hw⟩
    apply le_trans _ (card_le_card he)
    simp only [Finset.card_filter, sum_product]
    exact le_rfl
  have budget : ∑ i, (∑ u ∈ A i, #((A i).filter (G.Adj u))) ≤ #E * B := by
    calc
      _ ≤ ∑ i, #(E.filter (fun e => e.1 ∈ A i ∧ e.2 ∈ A i)) := sum_le_sum fun i _ => charge i
      _ = ∑ e ∈ E, #{i | e.1 ∈ A i ∧ e.2 ∈ A i} := by
        simp only [Finset.card_filter]
        rw [sum_comm]
      _ ≤ ∑ _e ∈ E, B := sum_le_sum overlap
      _ = _ := by simp
  have step (i : ι) : k * #(A i) ≤ k ^ 2 * G.indepNum + (∑ u ∈ A i, #((A i).filter (G.Adj u))) := by
    obtain ⟨J,_,hj,hh⟩ := peel G (A i) k
    exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj.card_le_indepNum) _)
  apply le_trans (Nat.mul_le_mul_left k count)
  rw [Finset.mul_sum]
  apply le_trans (sum_le_sum fun i _ => step i)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  exact Nat.add_le_add_left budget _

/-- Optimize the integer parameter without rounding any square roots. -/
lemma optimize (x y t a : ℕ)
    (h : ∀ k : ℕ, k * x ≤ t * (k ^ 2 * a) + y) :
    x ^ 2 ≤ 2 * a * (t * x + 2 * y * t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < x := Nat.pos_of_ne_zero hx
  let k := 2 * y / x + 1
  have hk : 0 < k := Nat.succ_pos _
  have hlo : 2 * y ≤ k * x := by
    have hq := Nat.mod_add_div (2 * y) x
    have hr := Nat.mod_lt (2 * y) hpos
    dsimp [k]
    rw [add_mul, one_mul, mul_comm (2 * y / x) x]
    omega
  have hhi : k * x ≤ 2 * y + x := by
    dsimp [k]
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) x
  have hb := h k
  have hc : k * x ≤ 2 * (t * (k ^ 2 * a)) := by omega
  have hd : x ≤ 2 * a * t * k := by
    apply Nat.le_of_mul_le_mul_left _ hk
    exact hc.trans_eq (by ring)
  calc
    x ^ 2 = x * x := pow_two x
    _ ≤ 2 * a * t * k * x := Nat.mul_le_mul_right _ hd
    _ = 2 * a * t * (k * x) := mul_assoc _ _ _
    _ ≤ 2 * a * t * (2 * y + x) := Nat.mul_le_mul_left _ hhi
    _ = _ := by ring

end Counting

lemma rescale (m D B t r b a : ℕ) (hd : 0 < D) (hf : t ≤ 48 * r * D)
    (hr : B * t ≤ 144 * D ^ 2)
    (h : (m * D) ^ 2 ≤ 2 * a * (t * (m * D) + 2 * (b * B) * t)) :
    m ^ 2 ≤ 2 * a * (48 * r * m + 288 * b) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd hd)
  calc
    _ = (m * D) ^ 2 := by ring
    _ ≤ _ := h
    _ = 2 * a * (t * (m * D) + 2 * b * (B * t)) := by ring
    _ ≤ 2 * a * (48 * r * D * (m * D) + 2 * b * (144 * D ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hf)
        (Nat.mul_le_mul_left _ hr))
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R4_H1_R1.H2 := by
  intro hstruct hgeom
  obtain ⟨c,hc,hc',C,hC,hN⟩ := hstruct
  refine ⟨c,hc,hc',C,hC,?_⟩
  intro k hk
  obtain ⟨N,hsize,halt⟩ := hN k hk
  suffices hcap : graphRamsey (cycleGraph 4) (completeGraph (Fin (2 ^ k))) ≤ N from
    (Nat.cast_le.mpr hcap).trans hsize
  unfold graphRamsey
  apply Nat.sInf_le
  intro G
  by_cases hc4 : (cycleGraph 4).IsContained G
  · exact Or.inl hc4
  right
  have hi : 2 ^ k ≤ G.indepNum := by
    by_contra hsmall
    have ha : G.indepNum ≤ 2 ^ k - 1 := by omega
    rcases halt G hc4 with ⟨S,j,_,hs⟩ | ⟨S,F,fld,ft,x,u,r,E,hq,hoff,hinj,hbad,hne,hs⟩
    · obtain ⟨J,_,hj,hj'⟩ := peel G S j
      have hx := Nat.mul_le_mul_left (j ^ 2) (hj.card_le_indepNum.trans ha)
      exact (not_lt_of_ge (hj'.trans (Nat.add_le_add_right hx _))) hs
    · obtain ⟨t,D,B,A,hd,hf,hr,hcount,hsub,havoid,hov⟩ :=
        hgeom N S F fld ft x u r hq hoff hinj
      have support : ∀ i v w, v ∈ A i → w ∈ A i → G.Adj v w → (v,w) ∈ E := by
        intro i v w hv hw hadj
        exact hbad v (hsub i hv) w (hsub i hw) hadj (havoid i v hv w hw hadj.ne)
      have hsq := optimize (#S * D) (#E * B) (Fintype.card (Fin t)) G.indepNum
        (fun j => cover_bound G A E (#S) D B j hcount support
          (fun e he => hov e.1 e.2 (hne e he)))
      rw [Fintype.card_fin] at hsq
      have hu := rescale _ _ _ _ _ _ _ hd hf hr hsq
      exact (not_lt_of_ge (hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ha)))) hs
  rw [← cliqueNum_compl] at hi
  rw [← not_cliqueFree_iff_top_isContained]
  intro hfree
  obtain ⟨s,hs⟩ := Gᶜ.exists_isNClique_cliqueNum
  exact (hfree.mono hi) s hs

end OMA.R_Erdos159_erdos_159_R4_H1_R1_H2_R1
