import OMAReductions.R_Erdos572_erdos_572_R3
import Mathlib

-- Credit: @kumagi
/-!
# Erdős 572: fractional penalties for the even branch

Source: https://www.erdosproblems.com/572. This is the even-k branch of
@adavidzh's reduction. The remaining problem is H2.

Allow a host graph to have cycles of length 2k. Assign nonnegative
penalties a(B) to sets of at least two edges. On each individual cycle
there must be an edge for which the sum of penalties on subsets of
the cycle containing the edge is at least one. For instance, charging
each cycle one unit works. A single pair of edges can also pay for
many cycles at once.

An edge of weight w contributes w, while B costs a(B) times the product
of its weights. This objective is affine in each coordinate. Rounding
preserves or improves it, as does deleting an edge carrying at least a
unit of penalty. The resulting graph is free of the forbidden cycle.
A common rescaling first handles any constant ratio of cost to weight.
The finite inequality and its quantitative converse (supersaturation)
work with arbitrary forbidden graphs.
-/
namespace OMA.R_Erdos572_erdos_572_R3_H1_R1
open SimpleGraph Finset Filter
open scoped Classical


/-- Deterministic rounding followed by deletion of overloaded elements. -/
def H1 : Prop :=
  ∀ (α : Type) (E : Finset α) (P : Finset (Finset α)) (w : α → ℝ)
    (a : Finset α → ℝ), (∀ i ∈ E, 0 ≤ w i ∧ w i ≤ 1) →
    (∀ B ∈ P, B ⊆ E ∧ 2 ≤ B.card ∧ 0 ≤ a B) →
    ∃ S ⊆ E, (∑ i ∈ E, w i) - (∑ B ∈ P, a B * ∏ i ∈ B, w i) ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, (∑ B ∈ P with B ⊆ S ∧ i ∈ B, a B) < 1

/-- At dyadic orders only, give a weighted host with a fractional cover
of its cycles by edge sets of size at least two. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    let n := 2^j
    ∃ (G : SimpleGraph (Fin n)) (P : Finset (Finset (Sym2 (Fin n))))
      (w : Sym2 (Fin n) → ℝ) (a : Finset (Sym2 (Fin n)) → ℝ),
      (∀ i ∈ G.edgeFinset, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∀ B ∈ P, B ⊆ G.edgeFinset ∧ 2 ≤ B.card ∧ 0 ≤ a B) ∧
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ ∑ i ∈ G.edgeFinset, w i ∧
      (∑ B ∈ P, a B * ∏ i ∈ B, w i) ≤ C * ∑ i ∈ G.edgeFinset, w i ∧
      ∀ H : SimpleGraph (Fin n), H ≤ G →
        (∃ f : Fin (2*k) ↪ Fin n, H = (cycleGraph (2*k)).map f) →
        ∃ i ∈ H.edgeFinset, 1 ≤ ∑ B ∈ P with B ⊆ H.edgeFinset ∧ i ∈ B, a B


variable {α : Type}

/-- Rounding a coordinate to the better endpoint cannot decrease an
objective which is affine in that coordinate. -/
private lemma endpoints (F : (α → ℝ) → ℝ)
    (hF : ∀ (w : α → ℝ) (i : α), F w =
      w i * F (Function.update w i 1) + (1-w i) * F (Function.update w i 0))
    (E : Finset α) (w : α → ℝ) (hw : ∀ i ∈ E, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ v : α → ℝ, F w ≤ F v ∧ (∀ i ∈ E, v i = 0 ∨ v i = 1) ∧
      ∀ i ∉ E, v i = w i := by
  induction E using Finset.induction_on generalizing w with
  | empty => exact ⟨w,le_rfl,by simp,by simp⟩
  | @insert i E hi ih =>
    obtain ⟨hl,hu⟩ := hw i (mem_insert_self _ _)
    have step : ∃ z : ℝ, (z = 0 ∨ z = 1) ∧ F w ≤ F (Function.update w i z) := by
      rcases le_total (F (Function.update w i 0)) (F (Function.update w i 1)) with h|h
      · exact ⟨1,Or.inr rfl,by linarith [hF w i, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]⟩
      · exact ⟨0,Or.inl rfl,by linarith [hF w i, mul_le_mul_of_nonneg_left h hl]⟩
    obtain ⟨z,hz,hstep⟩ := step
    obtain ⟨v,hv,hint,he⟩ := ih (Function.update w i z) (by
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact hw _ (mem_insert_of_mem hj))
    refine ⟨v,hstep.trans hv,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hm
      · rw [he _ hi, Function.update_self]
        exact hz
      · exact hint _ hm
    · intro j hj
      rw [he j (fun h => hj (mem_insert_of_mem h)),
        Function.update_of_ne (show j ≠ i by rintro rfl; simp at hj)]


private lemma linear_prod (w : α → ℝ) (i : α) (B : Finset α) :
    (∏ x ∈ B, w x) = w i * (∏ x ∈ B, Function.update w i 1 x) +
      (1-w i) * ∏ x ∈ B, Function.update w i 0 x := by
  have he (T : Finset α) (h : i ∉ T) (z : ℝ) :
      (∏ x ∈ T, Function.update w i z x) = ∏ x ∈ T, w x :=
    prod_congr rfl fun x hx => Function.update_of_ne (by rintro rfl; contradiction) _ _
  by_cases hi : i ∈ B
  · rw [← mul_prod_erase B w hi, ← mul_prod_erase B (Function.update w i 1) hi,
      ← mul_prod_erase B (Function.update w i 0) hi, he _ (notMem_erase _ _)]
    simp
  · rw [he B hi, he B hi]; ring

private lemma affine (E : Finset α) (P : Finset (Finset α)) (a : Finset α → ℝ) :
    let F := fun v : α → ℝ => (∑ i ∈ E, v i) - ∑ B ∈ P, a B * ∏ i ∈ B, v i
    ∀ (w : α → ℝ) (i : α), F w =
      w i * F (Function.update w i 1) + (1-w i) * F (Function.update w i 0) := by
  intro F w i
  have hs : (∑ j ∈ E, w j) = w i * (∑ j ∈ E, Function.update w i 1 j) +
      (1-w i) * ∑ j ∈ E, Function.update w i 0 j := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : j = i
    · simp [h]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; ring
  have hp : (∑ B ∈ P, a B * ∏ j ∈ B, w j) =
      w i * (∑ B ∈ P, a B * ∏ j ∈ B, Function.update w i 1 j) +
      (1-w i) * ∑ B ∈ P, a B * ∏ j ∈ B, Function.update w i 0 j := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    rw [linear_prod w i B]
    ring
  unfold F
  rw [hs,hp]
  ring


private lemma cleanup (P : Finset (Finset α)) (a : Finset α → ℝ)
    (hp : ∀ B ∈ P, 2 ≤ B.card ∧ 0 ≤ a B) (T : Finset α) :
    ∃ S ⊆ T, (T.card : ℝ) - (∑ B ∈ P with B ⊆ T, a B) ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, (∑ B ∈ P with B ⊆ S ∧ i ∈ B, a B) < 1 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ok : ∀ i ∈ T, (∑ B ∈ P with B ⊆ T ∧ i ∈ B, a B) < 1
    · exact ⟨T,Subset.rfl,sub_le_self _ (sum_nonneg fun _ h =>
        (hp _ (mem_filter.mp h).1).2),ok⟩
    push Not at ok
    obtain ⟨i,hi,hbad⟩ := ok
    obtain ⟨S,hs,hle,hgood⟩ := ih (T.erase i) (erase_ssubset hi)
    refine ⟨S,hs.trans (erase_subset _ _),?_,hgood⟩
    have he : (P.filter fun B => B ⊆ T.erase i) =
        (P.filter fun B => B ⊆ T).filter fun B => i ∉ B := by
      ext B
      simp only [mem_filter]
      constructor
      · rintro ⟨h,hb⟩
        exact ⟨⟨h,hb.trans (erase_subset _ _)⟩, fun h' => notMem_erase i T (hb h')⟩
      · rintro ⟨⟨h,hb⟩,hn⟩
        exact ⟨h,fun x hx => mem_erase.mpr ⟨fun e => hn (e ▸ hx),hb hx⟩⟩
    have ht : (P.filter fun B => B ⊆ T ∧ i ∈ B) =
        (P.filter fun B => B ⊆ T).filter fun B => i ∈ B := by
      ext; simp [and_assoc]
    rw [he] at hle
    rw [ht] at hbad
    have hsum := sum_filter_add_sum_filter_not (P.filter fun B => B ⊆ T) (fun B => i ∈ B) a
    have hc : ((T.erase i).card : ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one hi
    linarith

theorem rounding : H1 := by
  intro α E P w a hw hp
  obtain ⟨v,hv,hbin,_⟩ := endpoints _ (affine E P a) E w hw
  let T := E.filter fun x => v x = 1
  have bin (i) (h : i ∈ E) : v i = if i ∈ T then 1 else 0 := by
    rcases hbin i h with h'|h' <;> simp [T,h,h']
  have sumv : (∑ i ∈ E, v i) = (T.card : ℝ) := by
    rw [sum_congr rfl bin, sum_boole]
    simp [show E.filter (· ∈ T) = T by ext; simp [T]]
  have prods : (∑ B ∈ P, a B * ∏ i ∈ B, v i) =
      ∑ B ∈ P with B ⊆ T, a B := by
    rw [sum_filter]
    apply sum_congr rfl
    intro B hb
    rw [prod_congr rfl (fun i hi => bin i ((hp B hb).1 hi)), prod_boole]
    change a B * (if B ⊆ T then (1:ℝ) else 0) = _
    split <;> simp
  obtain ⟨S,hs,hle,hgood⟩ := cleanup P a (fun B h => (hp B h).2) T
  rw [sumv,prods] at hv
  exact ⟨S,hs.trans (filter_subset _ _),hv.trans hle,hgood⟩


private lemma bound_edges {n : ℕ} {V : Type} {F : SimpleGraph V}
    (G : SimpleGraph (Fin n)) [i : Fintype G.edgeSet] (h : F.Free G) :
    G.edgeFinset.card ≤ extremalNumber n F := by
  have ht := card_edgeFinset_le_extremalNumber h
  rw [Fintype.card_fin] at ht
  convert ht using 2
  exact congrArg (fun j => @SimpleGraph.edgeFinset _ G j) (Subsingleton.elim _ _)

/-- A finite estimate, valid for arbitrary forbidden graphs. The data need
only certify that any forbidden copy in a subgraph forces one edge to carry
at least one unit of penalty from sets still present in the subgraph. -/
theorem weighted_host (rounder : H1) {n : ℕ} {V : Type} (F : SimpleGraph V)
    (G : SimpleGraph (Fin n)) (P : Finset (Finset (Sym2 (Fin n))))
    (w : Sym2 (Fin n) → ℝ) (a : Finset (Sym2 (Fin n)) → ℝ)
    (hw : ∀ i ∈ G.edgeFinset, 0 ≤ w i ∧ w i ≤ 1)
    (hp : ∀ B ∈ P, B ⊆ G.edgeFinset ∧ 2 ≤ B.card ∧ 0 ≤ a B)
    (hcov : ∀ H : SimpleGraph (Fin n), H ≤ G → ¬ F.Free H →
       ∃ i ∈ H.edgeFinset, 1 ≤ ∑ B ∈ P with B ⊆ H.edgeFinset ∧ i ∈ B, a B) :
    (∑ i ∈ G.edgeFinset, w i) - (∑ B ∈ P, a B * ∏ i ∈ B, w i)
      ≤ (extremalNumber n F : ℝ) := by
  obtain ⟨S,hs,hbound,hclean⟩ := rounder _ G.edgeFinset P w a hw hp
  have sel : ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.edgeFinset = S := by
    refine ⟨G.deleteEdges (↑(G.edgeFinset \ S) : Set (Sym2 (Fin n))),deleteEdges_le _,?_⟩
    rw [edgeFinset_deleteEdges]
    exact Finset.sdiff_sdiff_eq_self hs
  obtain ⟨H,hle,he⟩ := sel
  have hf : F.Free H := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi,hl⟩ := hcov H hle hn
    rw [he] at hi hl
    apply (hclean i hi).not_ge
    apply hl.trans
    apply le_of_eq
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext
    simp
  have ht := bound_edges H hf
  rw [he] at ht
  exact hbound.trans (Nat.cast_le.mpr ht)


private lemma enlarge {m n q : ℕ} (hm : m ≤ n) (hq : 2 ≤ q) :
    extremalNumber m (cycleGraph q) ≤ extremalNumber n (cycleGraph q) := by
  let f := Fin.castLEEmb hm
  rw [← Fintype.card_fin m]
  apply (extremalNumber_le_iff _ _).mpr
  intro G _ hg
  have free : (cycleGraph q).Free (G.map f) := by
    rintro ⟨c⟩
    have has (x : Fin q) : ∃ y, (cycleGraph q).Adj x y := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hq
      exact ⟨x+1, cycleGraph_adj.mpr (Or.inr (by abel))⟩
    have pre (x) : ∃ u, f u = c x := by
      obtain ⟨y,h⟩ := has x
      obtain ⟨u,_,_,he,_⟩ := (map_adj f G _ _).mp (c.toHom.map_adj h)
      exact ⟨u,he⟩
    choose g he using pre
    apply hg
    refine ⟨⟨⟨g,?_⟩,?_⟩⟩
    · intro x y h
      apply map_adj_apply (f := f) |>.mp
      rw [he,he]
      exact c.toHom.map_adj h
    · intro x y h
      change g x = g y at h
      exact c.injective (by change c x = c y; rw [← he,← he,h])
  have h := bound_edges _ free
  apply le_trans _ h
  apply le_of_eq
  trans (G.map f).edgeFinset.card
  · convert (card_edgeFinset_map f G).symm using 2
    exact congrArg (fun j => @SimpleGraph.edgeFinset _ (G.map f) j) (Subsingleton.elim _ _)
  · rfl


private lemma thin (E : Finset α) (P : Finset (Finset α)) (w : α → ℝ)
    (a : Finset α → ℝ) (hw : ∀ i ∈ E, 0 ≤ w i ∧ w i ≤ 1)
    (hp : ∀ B ∈ P, B ⊆ E ∧ 2 ≤ B.card ∧ 0 ≤ a B)
    {d : ℕ} (hd : ∀ B ∈ P, d ≤ B.card) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∑ B ∈ P, a B * ∏ i ∈ B, (t * w i)) ≤
      t^d * (∑ B ∈ P, a B * ∏ i ∈ B, w i) := by
  rw [mul_sum]
  refine sum_le_sum fun B h => ?_
  obtain ⟨hB,_,ha⟩ := hp B h
  rw [prod_mul_distrib, prod_const, mul_left_comm (t^d) (a B)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ht hu (hd B h)) (prod_nonneg fun i hi => (hw i (hB hi)).1)) ha


/-- A quantitative converse. If every penalised set has at least d edges,
any weighted host sufficiently far above the extremal number must incur
a penalty of order W^d / ex^(d-1). The factor is obtained by optimising
the common rescaling of the edge weights. -/
theorem supersaturation {n : ℕ} {V : Type} (F : SimpleGraph V)
    (G : SimpleGraph (Fin n)) (P : Finset (Finset (Sym2 (Fin n))))
    (w : Sym2 (Fin n) → ℝ) (a : Finset (Sym2 (Fin n)) → ℝ)
    (hw : ∀ i ∈ G.edgeFinset, 0 ≤ w i ∧ w i ≤ 1)
    (hp : ∀ B ∈ P, B ⊆ G.edgeFinset ∧ 2 ≤ B.card ∧ 0 ≤ a B)
    (hcov : ∀ H : SimpleGraph (Fin n), H ≤ G → ¬ F.Free H →
       ∃ i ∈ H.edgeFinset, 1 ≤ ∑ B ∈ P with B ⊆ H.edgeFinset ∧ i ∈ B, a B)
    (d : ℕ) (hd : 2 ≤ d) (hs : ∀ B ∈ P, d ≤ B.card) :
    let W := ∑ i ∈ G.edgeFinset, w i
    let X : ℝ := extremalNumber n F
    let Z := ∑ B ∈ P, a B * ∏ i ∈ B, w i
    0 < X → d * X ≤ ((d:ℝ)-1) * W →
      ((d:ℝ)-1)^(d-1) * W^d ≤ (d:ℝ)^d * X^(d-1) * Z := by
  intro W X Z hx hlarge
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hD := sub_pos.mpr hd'
  have hw' : 0 < W := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hlarge) hD.le
  let t := (d:ℝ) * X / (((d:ℝ)-1) * W)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ hlarge (by positivity)
  have hr := weighted_host rounding F G P (fun i => t*w i) a (by
    intro i hi
    exact ⟨mul_nonneg ht (hw i hi).1,mul_le_one₀ ht1 (hw i hi).1 (hw i hi).2⟩) hp hcov
  rw [← mul_sum] at hr
  have hz : t*W - t^d*Z ≤ X :=
    (sub_le_sub_left (thin G.edgeFinset P w a hw hp hs ht ht1) _).trans hr
  have he : t * W - X = X / ((d:ℝ)-1) := by
    unfold t
    field_simp
    ring
  have hpw : X / ((d:ℝ)-1) ≤ t^d * Z := by linarith
  unfold t at hpw
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ hD (by positivity),mul_pow,mul_pow] at hpw
  have hy : 0 < X * ((d:ℝ)-1) := mul_pos hx hD
  apply le_of_mul_le_mul_left _ hy
  convert hpw using 1
  · rw [show ((d:ℝ)-1)^d = ((d:ℝ)-1)^(d-1) * ((d:ℝ)-1) from
      (pow_sub_one_mul (by omega) _).symm]
    ring
  · rw [show X^d = X^(d-1) * X from (pow_sub_one_mul (by omega) _).symm]
    ring


/-- For a monotone load test it suffices to check the edge sets of
individual copies, with no other host edges present. -/
private lemma lift_cover {n q : ℕ} (F : SimpleGraph (Fin q))
    (G : SimpleGraph (Fin n)) (P : Finset (Finset (Sym2 (Fin n))))
    (a : Finset (Sym2 (Fin n)) → ℝ) (ha : ∀ B ∈ P, 0 ≤ a B)
    (h : ∀ H : SimpleGraph (Fin n), H ≤ G →
        (∃ f : Fin q ↪ Fin n, H = F.map f) →
        ∃ i ∈ H.edgeFinset, 1 ≤ ∑ B ∈ P with B ⊆ H.edgeFinset ∧ i ∈ B, a B) :
    ∀ H : SimpleGraph (Fin n), H ≤ G → ¬ F.Free H →
       ∃ i ∈ H.edgeFinset, 1 ≤ ∑ B ∈ P with B ⊆ H.edgeFinset ∧ i ∈ B, a B := by
  intro H hle hbad
  obtain ⟨c⟩ := of_not_not hbad
  let f : Fin q ↪ Fin n := ⟨c,c.injective⟩
  have he : ∃ D : SimpleGraph (Fin n), D ≤ H ∧ D = F.map f := by
    refine ⟨F.map f,?_,rfl⟩
    intro x y hxy
    obtain ⟨u,v,hu,rfl,rfl⟩ := (map_adj f F _ _).mp hxy
    exact c.toHom.map_adj hu
  obtain ⟨D,hd,heq⟩ := he
  obtain ⟨i,hi,hcost⟩ := h D (hd.trans hle) ⟨f,heq⟩
  have sub : D.edgeFinset ⊆ H.edgeFinset := edgeFinset_mono hd
  refine ⟨i,sub hi,hcost.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)⟩
  · intro B hb
    obtain ⟨hB,hsub,hm⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hB,hsub.trans sub,hm⟩
  · exact fun B hb _ => ha B (mem_filter.mp hb).1


theorem main : H1 → H2 → OMA.R_Erdos572_erdos_572_R3.H1 := by
  intro rnd cert k hk he
  obtain ⟨c,C,hc,hC,h⟩ := cert k hk he
  let t := 1 / (1 + 2 * C)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  have ht2 : t * C ≤ 1/2 := by
    have hte : t * (1 + 2 * C) = 1 :=
      one_div_mul_cancel (by positivity)
    linarith
  let b := 1 + 1 / (k : ℝ)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.1 h
  refine ⟨t/2 * c / (2:ℝ)^b, by positivity, eventually_atTop.2 ⟨2^J, fun n hn => ?_⟩⟩
  let j := Nat.log 2 n
  let m := 2^j
  have hm : m ≤ n := Nat.pow_log_le_self 2 ((lt_of_lt_of_le (by positivity) hn).ne')
  have hn2 : (n:ℝ) ≤ 2*(m:ℝ) := by
    have hz := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ,mul_comm] at hz
    exact_mod_cast hz.le
  obtain ⟨G,P,w,a,hw,hp,hsize,hecost,hcov⟩ := hJ j (Nat.le_log_of_pow_le (by decide) hn)
  have hs := weighted_host rnd _ G P (fun i => t*w i) a (by
    intro i hi
    exact ⟨mul_nonneg ht.le (hw i hi).1, mul_le_one₀ ht1 (hw i hi).1 (hw i hi).2⟩)
    hp (lift_cover _ _ _ _ (fun B h => (hp B h).2.2) hcov)
  rw [← mul_sum] at hs
  have hu := (thin G.edgeFinset P w a hw hp (d := 2) (fun B h => (hp B h).2.1) ht.le ht1).trans
    (mul_le_mul_of_nonneg_left hecost (sq_nonneg t))
  let W := ∑ i ∈ G.edgeFinset, w i
  have hW : 0 ≤ W := sum_nonneg fun i hi => (hw i hi).1
  have loss : (∑ B ∈ P, a B * ∏ i ∈ B, t*w i) ≤ t/2 * W := by
    apply hu.trans
    convert mul_le_mul_of_nonneg_right ht2 (mul_nonneg ht.le hW) using 1 <;>
      dsimp [W] <;> ring
  calc
    _ ≤ t/2*c / (2:ℝ)^b * (2*(m:ℝ))^b :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn2 hb.le) (by positivity)
    _ = t/2 * (c * (m:ℝ)^b) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      field_simp
    _ ≤ t/2 * W := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ ≤ (extremalNumber m (cycleGraph (2*k)) : ℝ) := by
      apply le_trans _ hs
      change t/2*W ≤ t*W - _
      linarith
    _ ≤ _ := Nat.cast_le.mpr (enlarge hm (by omega))


/-- A genuinely free graph has the empty penalty family. Thus even with
the freedom to use fractional data, the criterion loses no cases. -/
theorem converse (h : OMA.R_Erdos572_erdos_572_R3.H1) : H2 := by
  intro k hk he
  obtain ⟨c,hc,hc'⟩ := h k hk he
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc'
  refine ⟨c/2,1,by positivity,by norm_num,eventually_atTop.2 ⟨N,fun j hj => ?_⟩⟩
  let n := 2^j
  let F := cycleGraph (2*k)
  let b := 1 + 1 / (k : ℝ)
  have hn : N ≤ n := hj.trans (Nat.lt_two_pow_self).le
  have hpos : 0 < n := by unfold n; positivity
  have hlt : c/2 * (n : ℝ)^b < (extremalNumber (Fintype.card (Fin n)) F : ℝ) := by
    rw [Fintype.card_fin]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self hc) (by positivity)) (hN n hn)
  obtain ⟨G,inst,hfree,hcard⟩ := (lt_extremalNumber_iff_of_nonneg F (by positivity)).mp hlt
  intro m
  refine ⟨G,∅, fun _ => 1, fun _ => 0, by simp, by simp, ?_, ?_, ?_⟩
  · simp only [sum_const,nsmul_eq_mul,mul_one]
    apply hcard.le.trans
    apply le_of_eq
    apply congrArg (fun t : Finset (Sym2 (Fin n)) => (t.card : ℝ))
    exact congrArg (fun i => @SimpleGraph.edgeFinset _ G i) (Subsingleton.elim _ _)
  · simp
  · rintro H hle ⟨f,rfl⟩
    exfalso
    apply hfree
    exact ⟨⟨⟨f, fun h => hle (map_adj_apply.mpr h)⟩, f.injective⟩⟩

end OMA.R_Erdos572_erdos_572_R3_H1_R1
