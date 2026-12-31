import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1

-- Reduction random-cluster-connectivity-positive-correlation.R2.H1.R1.H2.R1 of step random-cluster-connectivity-positive-correlation.R2.H1.R1.H2
-- Credit: @iKzN, AI-assisted with OpenAI Codex.
-- Source: arXiv:2610.00549, Conjecture 6.3. We use the lower sparse layers
-- of @Magicalliuning (#400676) and the graph lemmas of @0thomas (#351913).

/-!
Orient each nonzero coloring by putting the a-b connection in red.
Keep its path P red and swap all other colors. Whenever blue together
with P is acyclic, the new red forest has the very same path (H1).
Every negative coloring that allows this switch is paired with a positive
one. The remaining negatives have a cycle obstruction. Now keep the c-d
path instead and match again, using only the two remaining sets. H2 asks
for a counting bound on the final residue. Neither cancellation needs
sparsity or any restriction on rank.
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open OMA.R_random_cluster_connectivity_positive_correlation_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ (n : ℕ) (R : Finset (Sym2 (Fin n))) (a b : Fin n),
    R.card + CC R = n → CE a b R →
    let P := fun A : Finset (Sym2 (Fin n)) => A.filter fun e => ¬ CE a b (A.erase e)
    CE a b (P R) ∧ ∀ T : Finset (Sym2 (Fin n)), T.card + CC T = n → P R ⊆ T → P T = P R

def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Sym2 (Fin n))) (a b c d : Fin n),
      a ≠ b → c ≠ d → s(a,b) ≠ s(c,d) →
      s(a,b) ∉ H → s(c,d) ∉ H →
      CE a b H → CE c d H →
      (∀ u v, s(u,v) ∈ H → u ≠ v ∧ CE u v (H.erase s(u,v))) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v,u) ∈ H → s(v,w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v,t) ∈ H) →
      (∀ P ⊂ H, P.Nonempty → CC P + CC (H \ P) <
        n + CC H) →
      (∀ P ⊂ H, 2 ≤ P.card → CE a b (H \ P) → CE c d (H \ P) →
        CC P + CC (H \ P) + 1 < n + CC H) →
      H.card ≤ 3 * (H.card + CC H - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b U ∧ ¬ CE c d U ∧
      CE a b (insert f U) ∧ CE c d (insert f U)) →
      3 < H.card + CC H - n →
      H.card + 2 * CC H + 3 < 2 * n →
      (∀ P ⊆ H, 2 ≤ P.card → P.card + 2 + 2 * CC P ≤ 2 * n) →
      let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
      let W := fun u v (R : Finset (Sym2 (Fin n))) =>
        (H \ R) ∪ R.filter fun e => ¬ CE u v (R.erase e)
      let X := H.powerset.filter fun R => F R ∧ F (H \ R) ∧ CE a b R ∧ ¬ CE a b (H \ R)
      let N := X.filter fun R => ¬ CE c d R ∧ CE c d (H \ R)
      let G := X.filter fun R => CE c d R ∧ ¬ CE c d (H \ R)
      let L := N.filter fun R => ¬ F (W a b R)
      let K := G.filter fun R => W a b R ∉ N
      (L.filter fun R => W c d (H \ R) ∉ K).card ≤
        (K.filter fun R => H \ W c d R ∉ L).card

section

lemma flip_sum {α : Type*} [DecidableEq α] (K : Finset α) (g : Finset α → Finset α → ℤ) :
    (∑ A ∈ K.powerset, g A (K \ A)) = ∑ A ∈ K.powerset, g (K \ A) A := by
  refine sum_bij' (fun A _ => K \ A) (fun A _ => K \ A)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro A h
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)]

lemma filter_count {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ A ∈ T, if p A then (1:ℤ) else 0) = ((T.filter p).card : ℤ) := by
  rw [← sum_filter]
  simp

lemma oriented {α : Type*} [DecidableEq α] (H : Finset α) (F X Y : Finset α → Prop)
    [DecidablePred F] [DecidablePred X] [DecidablePred Y] :
    let V := H.powerset.filter fun R => F R ∧ F (H \ R) ∧ X R ∧ ¬ X (H \ R)
    let N := V.filter fun R => ¬ Y R ∧ Y (H \ R)
    let G := V.filter fun R => Y R ∧ ¬ Y (H \ R)
    let x := fun R => if X R then (1:ℤ) else 0
    let y := fun R => if Y R then (1:ℤ) else 0
    (∑ R ∈ H.powerset with F R ∧ F (H \ R),
       (x R - x (H \ R)) * (y R - y (H \ R))) = 2 * ((G.card : ℤ) - N.card) := by
  intro V N G x y
  let g (R B : Finset α) : ℤ := if F R ∧ F B ∧ X R ∧ ¬ X B then
    (if Y R ∧ ¬ Y B then 1 else 0) - (if ¬ Y R ∧ Y B then 1 else 0) else 0
  have hg : (∑ R ∈ H.powerset, g R (H \ R)) = (G.card : ℤ) - N.card := by
    rw [← filter_count V (fun R => Y R ∧ ¬ Y (H \ R)),
        ← filter_count V (fun R => ¬ Y R ∧ Y (H \ R)), ← sum_sub_distrib]
    unfold V
    rw [sum_filter]
  rw [← hg, two_mul, sum_filter]
  conv_rhs => rhs; rw [flip_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun R _ => ?_
  generalize H \ R = B
  by_cases r : F R
  · by_cases b : F B
    · by_cases xr : X R <;> by_cases xb : X B <;> by_cases yr : Y R <;>
        by_cases yb : Y B <;> norm_num [g,x,y,r,b,xr,xb,yr,yb]
    · simp [g,b]
  · simp [g,r]

lemma match_count {α : Type*} [DecidableEq α] (N G : Finset α) (f g : α → α)
    (hf : ∀ R ∈ N, f R ∈ G → g (f R) = R) (hg : ∀ R ∈ G, g R ∈ N → f (g R) = R) :
    (N.filter fun R => f R ∉ G).card + G.card =
      (G.filter fun R => g R ∉ N).card + N.card := by
  have he : (N.filter fun R => f R ∈ G).card = (G.filter fun R => g R ∈ N).card := by
    refine card_bij' (fun R _ => f R) (fun R _ => g R) ?_ ?_ ?_ ?_
    · intro R hr
      obtain ⟨h,h'⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨h', (hf R h h').symm ▸ h⟩
    · intro R hr
      obtain ⟨h,h'⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨h', (hg R h h').symm ▸ h⟩
    · exact fun R hr => hf R (mem_filter.mp hr).1 (mem_filter.mp hr).2
    · exact fun R hr => hg R (mem_filter.mp hr).1 (mem_filter.mp hr).2
  have h₁ := card_filter_add_card_filter_not (s := N) (fun R => f R ∈ G)
  have h₂ := card_filter_add_card_filter_not (s := G) (fun R => g R ∈ N)
  omega

lemma keep_path (path : H1) {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b : Fin n) :
    let F := fun R : Finset (Sym2 (Fin n)) => R.card + CC R = n
    let P := fun R : Finset (Sym2 (Fin n)) => R.filter fun e => ¬ CE a b (R.erase e)
    let W := fun R => (H \ R) ∪ P R
    ∀ R ⊆ H, F R → CE a b R → ¬ CE a b (H \ R) → F (W R) →
      W R ⊆ H ∧ F (H \ W R) ∧ CE a b (W R) ∧ ¬ CE a b (H \ W R) ∧
        H \ W R ⊆ R ∧ W (W R) = R := by
  intro F P W R hR fr xr xb ft
  have hp : P R ⊆ R := filter_subset _ _
  have pt : P R ⊆ W R := subset_union_right
  have h := path n R a b fr xr
  have hc : CE a b (P R) := h.1
  have eq : P (W R) = P R := h.2 _ ft pt
  have sub : W R ⊆ H := union_subset sdiff_subset (hp.trans hR)
  have diff : H \ W R = R \ P R := by
    ext e
    simp only [W, mem_sdiff, mem_union]
    have hem : e ∈ R → e ∈ H := fun he => hR he
    tauto
  have le : H \ W R ⊆ R := diff ▸ sdiff_subset
  have fb : F (H \ W R) := by
    have ub := nullity_mono le
    have lb := rank_size (H \ W R)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at lb
    unfold F at fr ⊢
    omega
  refine ⟨sub, fb, inc_conn pt hc, ?_, le, ?_⟩
  · intro hn
    have np : (P R).Nonempty := by
      by_contra! h0
      rw [h0] at hc
      exact xb (inc_conn (empty_subset _) hc)
    obtain ⟨e,he⟩ := np
    have es : H \ W R ⊆ R.erase e :=
      subset_erase.mpr ⟨le,fun hh => (mem_sdiff.mp hh).2 (pt he)⟩
    exact (mem_filter.mp he).2 (inc_conn es hn)
  · change (H \ W R) ∪ P (W R) = R
    rw [eq, diff, sdiff_union_of_subset hp]

set_option maxHeartbeats 850000 in
lemma two_passes (path : H1) {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b c d : Fin n) :
    let F := fun A : Finset (Sym2 (Fin n)) => A.card + CC A = n
    let W := fun u v (R : Finset (Sym2 (Fin n))) =>
      (H \ R) ∪ R.filter fun e => ¬ CE u v (R.erase e)
    let X := H.powerset.filter fun R => F R ∧ F (H \ R) ∧ CE a b R ∧ ¬ CE a b (H \ R)
    let N := X.filter fun R => ¬ CE c d R ∧ CE c d (H \ R)
    let G := X.filter fun R => CE c d R ∧ ¬ CE c d (H \ R)
    let L := N.filter fun R => ¬ F (W a b R)
    let K := G.filter fun R => W a b R ∉ N
    let x := fun A => if CE a b A then (1:ℤ) else 0
    let y := fun A => if CE c d A then (1:ℤ) else 0
    (∑ R ∈ H.powerset with F R ∧ F (H \ R),
       (x R - x (H \ R)) * (y R - y (H \ R))) =
      2 * (((K.filter fun R => H \ W c d R ∉ L).card : ℤ) -
        (L.filter fun R => W c d (H \ R) ∉ K).card) := by
  intro F W X N G L K x y
  have info {R} (h : R ∈ X) :
      R ⊆ H ∧ F R ∧ F (H \ R) ∧ CE a b R ∧ ¬ CE a b (H \ R) := by
    obtain ⟨hs,rest⟩ := mem_filter.mp h
    exact ⟨mem_powerset.mp hs,rest⟩
  have move {R} (h : R ∈ X) (ft : F (W a b R)) :
      W a b R ∈ X ∧ H \ W a b R ⊆ R ∧ W a b (W a b R) = R := by
    obtain ⟨hs,fr,_,xr,xb⟩ := info h
    obtain ⟨sub,fb,xt,xt',rest⟩ := keep_path path H a b R hs fr xr xb ft
    exact ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,ft,fb,xt,xt'⟩,rest⟩
  -- First pass. On the negative side the forest test alone suffices.
  have pass₁ : L.card + G.card = K.card + N.card := by
    have eq : L = N.filter fun R => W a b R ∉ G := by
      refine filter_congr fun R hr => not_congr ?_
      obtain ⟨h,nr,yb⟩ := mem_filter.mp hr
      constructor
      · intro ft
        obtain ⟨hx,sub,_⟩ := move h ft
        have le : H \ R ⊆ W a b R := subset_union_left
        exact mem_filter.mpr ⟨hx, inc_conn le yb, fun t => nr (inc_conn sub t)⟩
      · exact fun hg => (info (mem_filter.mp hg).1).2.1
    rw [eq]
    refine match_count N G (W a b) (W a b) ?_ ?_
    · intro R hr ht
      exact (move (mem_filter.mp hr).1 (info (mem_filter.mp ht).1).2.1).2.2
    · intro R hr ht
      exact (move (mem_filter.mp hr).1 (info (mem_filter.mp ht).1).2.1).2.2
  -- Second pass. Complement on the negative side to put c-d in red.
  have pass₂ := match_count L K (fun R => W c d (H \ R)) (fun R => H \ W c d R)
  have fwd : ∀ R ∈ L, W c d (H \ R) ∈ K → H \ W c d (W c d (H \ R)) = R := by
    intro R hr ht
    obtain ⟨hx,ny,hy⟩ := mem_filter.mp (mem_filter.mp hr).1
    obtain ⟨hs,_,fb,_⟩ := info hx
    have ft := (info (mem_filter.mp (mem_filter.mp ht).1).1).2.1
    have nn : ¬ CE c d (H \ (H \ R)) := by rwa [Finset.sdiff_sdiff_eq_self hs]
    have eq : W c d (W c d (H \ R)) = H \ R :=
      (keep_path path H c d _ sdiff_subset fb hy nn ft).2.2.2.2.2
    rw [eq, Finset.sdiff_sdiff_eq_self hs]
  have rev : ∀ R ∈ K, H \ W c d R ∈ L → W c d (H \ (H \ W c d R)) = R := by
    intro R hr ht
    obtain ⟨hx,hy,ny⟩ := mem_filter.mp (mem_filter.mp hr).1
    obtain ⟨hs,fr,_⟩ := info hx
    have sub : W c d R ⊆ H := union_subset sdiff_subset ((filter_subset _ R).trans hs)
    have ft := (info (mem_filter.mp (mem_filter.mp ht).1).1).2.2.1
    rw [Finset.sdiff_sdiff_eq_self sub] at ft ⊢
    exact (keep_path path H c d R hs fr hy ny ft).2.2.2.2.2
  specialize pass₂ fwd rev
  have sign := oriented H F (CE a b) (CE c d)
  change (∑ R ∈ H.powerset with F R ∧ F (H \ R),
      (x R - x (H \ R)) * (y R - y (H \ R))) = 2 * ((G.card : ℤ) - N.card) at sign
  rw [sign]
  omega

end

theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1.H2 := by
  intro path remn n H a b c d ha hb hne he hf hx hy br deg cut sep den piv lb sz sp
  specialize remn n H a b c d ha hb hne he hf hx hy br deg cut sep den piv lb sz sp
  have eq := two_passes path H a b c d
  dsimp only at eq remn ⊢
  rw [eq]
  exact mul_nonneg (by decide) (sub_nonneg.mpr (Int.ofNat_le.mpr remn))

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1
