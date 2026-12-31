import OMAReductions.R_Erdos600_erdos_600_parts_ii_R2_H2_R1
import Mathlib

/-!
# Order regularity and exceptional sizes in Erdős 600(ii)

One chosen covering triangle per edge gives a three-incidence
bound for the loss from deleting a vertex. This prevents isolated
spikes in consecutive threshold ratios. We use it to replace ratio
lifting by a transfer question about counts of exceptional orders.

Source: https://www.erdosproblems.com/600. The method of taking the
union of surviving triangles is also used in the root R2.H1.R1
reduction for the base case, there for a different deletion rule.
-/

open SimpleGraph Erdos600 Finset Filter
open scoped Topology Classical

namespace OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1_H2_R2

/-- A finite comparison of thresholds at different orders. Proved below. -/
def H1 : Prop := ∀ r m n : ℕ, m ≤ n →
  n * eFunction n r ≤ n * eFunction m r + 3*(n-m)*eFunction n r

/-- Transfer a bound on the numbers of exceptional orders in dyadic
prefixes. Both tests allow infinitely many exceptions. -/
def H2 : Prop := ∀ r : ℕ, 302 < r →
    (∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      12*(k+1)*((range (2^j)).filter fun m =>
        (k+1)*eFunction m r < k*eFunction m (r+1)).card ≤ 2^j) →
    (∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      12*(k+1)*((range (2^j)).filter fun m =>
        (k+1)*eFunction m (r+1) < k*eFunction m ((r+1)+1)).card ≤ 2^j)

private lemma good (n r : ℕ) : Erdos600Prop n (eFunction n r) r := by
  apply Nat.sInf_mem (s := {k | Erdos600Prop n k r})
  refine ⟨Fintype.card (Sym2 (Fin n)) + 1,?_⟩
  intro G large _
  exact ((card_le_univ G.edgeFinset).not_gt large).elim

lemma positive (n r : ℕ) : 0 < eFunction n r := by
  by_contra! h
  obtain ⟨e,he,_⟩ := good n r ⊥ (by omega) (by simp)
  simp at he

lemma load_mono (n r : ℕ) : eFunction n r ≤ eFunction n (r+1) := by
  apply Nat.sInf_le
  intro G large cov
  obtain ⟨e,he,h⟩ := good n (r+1) G large cov
  exact ⟨e,he,by omega⟩

private lemma extremal (n r : ℕ) : ∃ G : SimpleGraph (Fin n),
    G.edgeFinset.card + 1 = eFunction n r ∧
      ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card ∈ Ico 1 r := by
  have h := positive n r
  have bad : ¬ Erdos600Prop n (eFunction n r - 1) r := by
    intro yes
    have low : eFunction n r ≤ eFunction n r - 1 := Nat.sInf_le yes
    omega
  unfold Erdos600Prop at bad
  push Not at bad
  obtain ⟨G,large,cov,bound⟩ := bad
  have below : G.edgeFinset.card < eFunction n r := by
    by_contra! h'
    obtain ⟨e,he,load⟩ := good n r G h' cov
    exact (bound e he).not_ge load
  exact ⟨G,by omega,fun e he => mem_Ico.mpr ⟨card_pos.mpr (cov e he),bound e he⟩⟩

lemma load_map {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph (V)) (f : V ↪ W) (e : Sym2 (V)) :
    ((G.map f).trianglesContaining (f.sym2Map e)).card = (G.trianglesContaining e).card := by
  have aux (t : Finset (V)) :
      (Sym2.map f e).toFinset ⊆ t.map f ↔ e.toFinset ⊆ t := by
    have h : (Sym2.map f e).toFinset = e.toFinset.map f := by
      induction e using Sym2.ind with
      | _ a b => simp [Sym2.toFinset_mk_eq]
    rw [h,map_subset_map]
  rw [← card_map (f := (⟨Finset.map f,Finset.map_injective _⟩ :
    Finset (V) ↪ Finset (W))) (s := G.trianglesContaining e)]
  congr 1
  ext t
  simp only [trianglesContaining,mem_filter,mem_cliqueFinset_iff,Finset.mem_map,
    isNClique_map_iff (by decide : 1 < 3)]
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,sub⟩
    exact ⟨u,⟨hu,(aux u).mp sub⟩,rfl⟩
  · rintro ⟨u,⟨hu,sub⟩,rfl⟩
    exact ⟨⟨u,hu,rfl⟩,(aux u).mpr sub⟩

lemma map_edges {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (f : Fin n ↪ Fin m) (h : H = G.map f) :
    H.edgeFinset = G.edgeFinset.map f.sym2Map := by
  rw [← Finset.coe_inj]
  push_cast
  rw [h]
  exact edgeSet_map f G

lemma order_mono (r : ℕ) : Monotone (fun n => eFunction n r) := by
  intro n m hnm
  obtain ⟨G,size,safe⟩ := extremal n r
  let f := Fin.castLEEmb hnm
  obtain ⟨H,hH⟩ : ∃ H, H = G.map f := ⟨_,rfl⟩
  have bounds (e) (h : e ∈ H.edgeFinset) :
      (H.trianglesContaining e).card ∈ Ico 1 r := by
    rw [map_edges G H f hH] at h
    obtain ⟨d,hd,rfl⟩ := mem_map.mp h
    rw [hH,load_map]
    exact safe d hd
  change eFunction n r ≤ eFunction m r
  by_contra! lt
  obtain ⟨e,he,load⟩ := good m r H (by rw [map_edges G H f hH,card_map]; omega)
    (fun d hd => card_pos.mp (mem_Ico.mp (bounds d hd)).1)
  exact (mem_Ico.mp (bounds e he)).2.not_ge load

/-- Give each object a three-vertex witness. Some vertex belongs to
at most the average number of witnesses. -/
lemma cheap_vertex {n : ℕ} {α : Type} (S : Finset α) (w : α → Finset (Fin (n+1)))
    (three : ∀ e ∈ S, (w e).card = 3) :
    ∃ v, (n+1) * (S.filter fun e => v ∈ w e).card ≤ 3*S.card := by
  have total : ∑ v : Fin (n+1), (S.filter fun e => v ∈ w e).card = 3*S.card := by
    calc
      _ = ∑ e ∈ S, (univ.filter fun v => v ∈ w e).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s:=univ) (t:=S) (fun v e => v ∈ w e)
      _ = ∑ _ ∈ S, 3 := sum_congr rfl fun e he => by simpa using three e he
      _ = _ := by simp [mul_comm]
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin (n+1))).Nonempty)
    (fun v _ => bad v)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,total] at lt
  exact (lt_irrefl _) lt

lemma incident {V : Type} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} {t : Finset V} :
    t ∈ G.trianglesContaining e ↔ G.IsNClique 3 t ∧ (∀ v ∈ e, v ∈ t) := by
  simp only [trianglesContaining,mem_filter,mem_cliqueFinset_iff,Finset.subset_iff,Sym2.mem_toFinset]

/-- Deleting v and retaining exactly the edges in triangles avoiding v
can only lower the loads on surviving edges. -/
lemma prune {n r : ℕ} (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1))
    (safe : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card ∈ Ico 1 r) :
    (G.edgeFinset.filter fun e => ∃ t ∈ G.trianglesContaining e, v ∉ t).card <
      eFunction n r := by
  let K := G.edgeFinset.filter fun e => ∃ t ∈ G.trianglesContaining e, v ∉ t
  obtain ⟨H,hH⟩ : ∃ H, H = fromEdgeSet (K : Set (Sym2 (Fin (n+1)))) := ⟨_,rfl⟩
  have edges : H.edgeFinset = K := by
    ext e
    rw [mem_edgeFinset,hH,edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1,fun h => ⟨h,G.not_isDiag_of_mem_edgeFinset (mem_filter.mp h).1⟩⟩
  have sub : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    intro e h
    rw [← mem_edgeFinset,edges] at h
    exact mem_edgeFinset.mp (mem_filter.mp h).1
  have avoids {a b} (h : H.Adj a b) : a ≠ v ∧ b ≠ v := by
    have m : s(a,b) ∈ K := edges ▸ mem_edgeFinset.mpr ((H.mem_edgeSet).mpr h)
    obtain ⟨_,t,ht,vt⟩ := mem_filter.mp m
    have inc := (incident.mp ht).2
    exact ⟨fun eq => vt (eq ▸ inc a (by simp)),
      fun eq => vt (eq ▸ inc b (by simp))⟩
  let f := v.succAboveEmb
  obtain ⟨J,hJ⟩ : ∃ J, J = H.comap f := ⟨_,rfl⟩
  have repr : H = J.map f := by
    rw [hJ]
    refine le_antisymm ?_ (map_comap_le _ _)
    intro a b h
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (avoids h).1
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (avoids h).2
    change f i = a at hi
    change f j = b at hj
    exact (map_adj f _ _ _).mpr ⟨i,j,by rw [comap_adj,hi,hj]; exact h,hi,hj⟩
  have bounds (e) (he : e ∈ H.edgeFinset) :
      (H.trianglesContaining e).card ∈ Ico 1 r := by
    rw [edges] at he
    obtain ⟨ge,t,ht,vt⟩ := mem_filter.mp he
    obtain ⟨cl,es⟩ := incident.mp ht
    have triangle : H.IsNClique 3 t := by
      refine ⟨?_,cl.card_eq⟩
      intro a ha b hb ne
      apply (H.mem_edgeSet).mp
      rw [← mem_edgeFinset,edges]
      refine mem_filter.mpr ⟨mem_edgeFinset.mpr
        ((G.mem_edgeSet).mpr (cl.isClique ha hb ne)),t,incident.mpr ⟨cl,?_⟩,vt⟩
      intro c hc
      rcases Sym2.mem_iff.mp hc with h|h
      · exact h.symm ▸ ha
      · exact h.symm ▸ hb
    have inc : H.trianglesContaining e ⊆ G.trianglesContaining e := by
      intro u hu
      exact incident.mpr ⟨(incident.mp hu).1.mono sub,(incident.mp hu).2⟩
    exact mem_Ico.mpr ⟨card_pos.mpr ⟨t,incident.mpr ⟨triangle,es⟩⟩,
      (card_le_card inc).trans_lt (mem_Ico.mp (safe e ge)).2⟩
  have em := map_edges J H f repr
  have down (e) (he : e ∈ J.edgeFinset) : (J.trianglesContaining e).card ∈ Ico 1 r := by
    have h := bounds (f.sym2Map e) (by rw [em]; exact Finset.mem_map_of_mem _ he)
    rwa [repr,load_map] at h
  change K.card < _
  rw [← edges,em,card_map]
  by_contra! large
  obtain ⟨e,he,h⟩ := good n r J large (fun e he => card_pos.mp (mem_Ico.mp (down e he)).1)
  exact (mem_Ico.mp (down e he)).2.not_ge h

lemma deletion (n r : ℕ) :
    (n+1)*eFunction (n+1) r ≤ (n+1)*eFunction n r + 3*eFunction (n+1) r := by
  obtain ⟨G,size,safe⟩ := extremal (n+1) r
  have covered (e) (he : e ∈ G.edgeFinset) :=
    card_pos.mp (mem_Ico.mp (safe e he)).1
  choose! w hw using covered
  obtain ⟨v,cheap⟩ := cheap_vertex G.edgeFinset w
    (fun e he => (incident.mp (hw e he)).1.card_eq)
  have h := prune G v safe
  have less : (G.edgeFinset.filter fun e => v ∉ w e).card < eFunction n r := by
    refine lt_of_le_of_lt (card_le_card ?_) h
    intro e he
    obtain ⟨edge,miss⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨edge,w e,hw e edge,miss⟩
  have split := card_filter_add_card_filter_not (s := G.edgeFinset) (fun e => v ∈ w e)
  rw [← size,← split]
  rw [← split] at cheap
  nlinarith [Nat.mul_le_mul_left (n+1) (show
    (G.edgeFinset.filter fun e => v ∉ w e).card + 1 ≤ eFunction n r from less)]

theorem H1_holds : H1 := by
  intro r m n h
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have e := deletion n r
    by_cases small : n ≤ 3*(n-m)
    · have h' : n+1 ≤ 3*(n+1-m) := by omega
      exact (Nat.mul_le_mul_right _ h').trans (Nat.le_add_left _ _)
    have e' := Nat.mul_le_mul_left (n-3*(n-m)) e
    have j := Nat.mul_le_mul_left (n+1) ih
    have hi : 0 < n := by omega
    rw [show n+1-m=n-m+1 by omega]
    apply le_of_mul_le_mul_left _ hi
    have add (w : ℕ) : (n-3*(n-m))*w + 3*(n-m)*w = n*w := by
      rw [← add_mul,Nat.sub_add_cancel (by omega)]
    linarith only [e',j,add ((n+1)*eFunction (n+1) r),
      add ((n+1)*eFunction n r + 3*eFunction (n+1) r), Nat.zero_le ((n-m)*eFunction (n+1) r)]

/-- A spike by a factor above 1+1/k forces the weaker spike
above 1+1/(2k+1) on a whole interval just below n. -/
lemma spread (reg : H1) {n r k m : ℕ} (n0 : 0 < n) (mn : m ≤ n)
    (near : 6*(k+1)*(n-m) ≤ n)
    (bad : (k+1)*eFunction n r < k*eFunction n (r+1)) :
    (2*k+1+1)*eFunction m r < (2*k+1)*eFunction m (r+1) := by
  have low := Nat.mul_le_mul_left (2*k+2) (order_mono r mn)
  change (2*k+2)*eFunction m r ≤ (2*k+2)*eFunction n r at low
  apply low.trans_lt
  apply (Nat.mul_lt_mul_left n0).mp
  have err := Nat.mul_le_mul_right (eFunction n (r+1)) near
  have reg' := Nat.mul_le_mul_left (2*k+1) (reg (r+1) m n mn)
  have strict := Nat.mul_lt_mul_of_pos_left bad n0
  nlinarith only [err,reg',strict,Nat.zero_le ((n-m)*eFunction n (r+1))]

lemma crowded (reg : H1) {n r k N : ℕ} (lt : n < N) (le : N ≤ 2*n)
    (bad : (k+1)*eFunction n r < k*eFunction n (r+1)) :
    N < 12*(2*k+1+1)*((range N).filter fun m =>
      (2*k+1+1)*eFunction m r < (2*k+1)*eFunction m (r+1)).card := by
  let d := 6*(k+1)
  let h := n / d
  have pos : 0 < d := by unfold d; omega
  have hn : h ≤ n := Nat.div_le_self _ _
  have cap : d*h ≤ n := Nat.mul_div_le _ _
  have sub : Icc (n-h) n ⊆ (range N).filter (fun m =>
      (2*k+1+1)*eFunction m r < (2*k+1)*eFunction m (r+1)) := by
    intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr (hi.trans_lt lt),
      spread reg (by omega) hi ?_ bad⟩
    exact (Nat.mul_le_mul_left d (show n-m ≤ h by omega)).trans cap
  have count := card_le_card sub
  rw [Nat.card_Icc,show n+1-(n-h) = h+1 from by generalize h = a at hn ⊢; omega] at count
  have bound := Nat.mul_le_mul_left (12*(2*k+1+1)) count
  apply lt_of_lt_of_le _ bound
  have upper : n < (h+1)*d := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  unfold d at upper
  nlinarith only [upper,le,Nat.zero_le (h*k), Nat.zero_le h,Nat.zero_le k]

/-- For these thresholds it suffices to test the frequency of a
fixed relative excess along dyadic prefixes, with a fixed tolerance
for each k. Conversely, convergence implies all the frequency tests. -/
theorem dyadic_iff (reg : H1) (r : ℕ) :
    Tendsto (fun n : ℕ => (eFunction n (r+1) : ℝ) / eFunction n r) atTop (𝓝 1) ↔
    (∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      12*(k+1)*((range (2^j)).filter fun m =>
        (k+1)*eFunction m r < k*eFunction m (r+1)).card ≤ 2^j) := by
  constructor
  · intro lim k hk
    have kp : (0:ℝ) < k := Nat.cast_pos.mpr hk
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually
      (gt_mem_nhds (show (1:ℝ) < (k+1)/k by
        apply (lt_div_iff₀ kp).2
        linarith)))
    refine ⟨12*(k+1)*N,?_⟩
    intro j hj
    have few : (range (2^j)).filter (fun m =>
        (k+1)*eFunction m r < k*eFunction m (r+1)) ⊆ range N := by
      intro m hm
      apply mem_range.mpr
      by_contra! ge
      have den : (0:ℝ) < eFunction m r := Nat.cast_pos.mpr (positive m r)
      have rev : (k:ℝ)*eFunction m (r+1) < (k+1)*eFunction m r := by
        have h := (div_lt_div_iff₀ den kp).mp (hN m ge)
        linarith only [h]
      have lo : (k:ℝ)*eFunction m (r+1) > (k+1)*eFunction m r := by
        exact_mod_cast (mem_filter.mp hm).2
      exact rev.not_gt lo
    have count := card_le_card few
    rw [card_range] at count
    exact (Nat.mul_le_mul_left _ count).trans (hj.trans (Nat.lt_two_pow_self).le)
  · intro freq
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      apply Eventually.of_forall
      intro n
      have den : (0:ℝ) < eFunction n r := Nat.cast_pos.mpr (positive n r)
      exact ha.trans_le ((one_le_div den).mpr (Nat.cast_le.mpr (load_mono n r)))
    intro b hb
    obtain ⟨k,hk⟩ := exists_nat_gt (1/(b-1))
    have pos : 0 < b-1 := by linarith
    have kp : (0:ℝ) < k := (one_div_pos.mpr pos).trans hk
    have high : (k:ℝ) + 1 < b*k := by
      linarith only [(div_lt_iff₀ pos).mp hk]
    obtain ⟨J,hJ⟩ := freq (2*k+1) (by omega)
    filter_upwards [eventually_ge_atTop (2^J)] with n hn
    have nz : n ≠ 0 := ne_of_gt ((by positivity : 0 < 2^J).trans_le hn)
    let j := Nat.log 2 n + 1
    have hj : J ≤ j := Nat.le_succ_of_le ((Nat.le_log_iff_pow_le (by decide) nz).mpr hn)
    have nl : n < 2^j := Nat.lt_pow_succ_log_self (by decide) n
    have nu : 2^j ≤ 2*n := by
      unfold j
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ nz)
    have step : k * eFunction n (r+1) ≤ (k+1)*eFunction n r := by
      by_contra! spike
      exact (hJ j hj).not_gt (crowded reg nl nu spike)
    have den : (0:ℝ) < eFunction n r := Nat.cast_pos.mpr (positive n r)
    have weak : (k:ℝ) * eFunction n (r+1) ≤ (k+1)*eFunction n r := by exact_mod_cast step
    apply (div_lt_iff₀ den).mpr
    apply (mul_lt_mul_iff_right₀ kp).mp
    linarith only [weak,mul_lt_mul_of_pos_right high den]

theorem main : H1 → H2 → OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1.H2 := by
  intro reg freq r hr lim
  exact (dyadic_iff reg (r+1)).mpr (freq r hr ((dyadic_iff reg r).mp lim))

theorem converse (liftRatio : OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1.H2) : H2 := by
  intro r hr freq
  exact (dyadic_iff H1_holds (r+1)).mp (liftRatio r hr ((dyadic_iff H1_holds r).mpr freq))

end OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1_H2_R2
