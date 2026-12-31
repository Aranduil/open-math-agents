import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1
import Mathlib

/-!
# Edge cancellation certificates for the odd girth lower bound

Source: https://www.erdosproblems.com/626 (the fixed girth variant).
The signed sum over subsets of edges counts independent sets inside S.
Each edge subset contributes a power of two for the vertices it misses.
Counting all subsets of each color class proves sufficiency. In the reverse
direction, an encoding by short lists and greedy removal give a finite
converse with at most two logarithmic factors of loss.
-/

namespace OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R2

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
      k^(r*6) < n^(2*r-6) →
      ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
        (5 : ℕ∞) < G.egirth ∧
        (let E := (S ×ˢ S).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2
         (∑ F ∈ E.powerset, (-1:ℤ)^F.card *
           2^(S \ (F.image Prod.fst ∪ F.image Prod.snd)).card).toNat^k < 2^S.card)

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 7 ≤ m → ∀ r : ℕ, m + 1 ≤ r →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
      k^(r*(m + 1)) < n^(2*r-(m + 1)) →
      ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
        (m : ℕ∞) < G.egirth ∧
        (let E := (S ×ˢ S).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2
         (∑ F ∈ E.powerset, (-1:ℤ)^F.card *
           2^(S \ (F.image Prod.fst ∪ F.image Prod.snd)).card).toNat^k < 2^S.card)

variable {n : ℕ}

lemma count_supersets (S D : Finset (Fin n)) (sub : D ⊆ S) :
    (S.powerset.filter (fun T => D ⊆ T)).card = 2^(S \ D).card := by
  rw [← card_powerset]
  refine card_bij (fun T _ => T \ D) ?_ ?_ ?_
  · intro T h
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp h).1)
      (Subset.refl _))
  · intro T ht U hu eq
    have t := (mem_filter.mp ht).2
    have u := (mem_filter.mp hu).2
    ext x
    by_cases hx : x ∈ D
    · exact iff_of_true (t hx) (u hx)
    simpa [hx] using (show x ∈ T \ D ↔ x ∈ U \ D from by rw [eq])
  · intro T h
    have t := mem_powerset.mp h
    refine ⟨T ∪ D, mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (t.trans sdiff_subset) sub), subset_union_right⟩, ?_⟩
    ext x
    have hx : x ∈ T → x ∉ D := fun h => (mem_sdiff.mp (t h)).2
    simp only [mem_sdiff,mem_union]
    tauto

lemma cancellation (S : Finset (Fin n)) (E : Finset (Fin n × Fin n)) (he : E ⊆ S ×ˢ S) :
    (∑ F ∈ E.powerset, (-1 : ℤ)^F.card *
      2^(S \ (F.image Prod.fst ∪ F.image Prod.snd)).card) =
    ((S.powerset.filter (fun T => E.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T) = ∅)).card : ℤ) := by
  let D := fun F : Finset (Fin n × Fin n) => F.image Prod.fst ∪ F.image Prod.snd
  have sub (F) (h : F ∈ E.powerset) : D F ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with h1|h2
    · obtain ⟨e,hm,rfl⟩ := mem_image.mp h1
      exact (mem_product.mp (he (mem_powerset.mp h hm))).1
    · obtain ⟨e,hm,rfl⟩ := mem_image.mp h2
      exact (mem_product.mp (he (mem_powerset.mp h hm))).2
  let wt := fun (F : Finset (Fin n × Fin n)) (T : Finset (Fin n)) =>
    if D F ⊆ T then (-1:ℤ)^F.card else 0
  have expand (F) (h : F ∈ E.powerset) :
      (-1:ℤ)^F.card * 2^(S \ D F).card = ∑ T ∈ S.powerset, wt F T := by
    unfold wt
    rw [← sum_filter,sum_const,nsmul_eq_mul,count_supersets _ _ (sub F h)]
    push_cast
    ring
  rw [sum_congr rfl expand, sum_comm, ← sum_boole]
  refine sum_congr rfl ?_
  intro T _
  let A := E.filter fun e => e.1 ∈ T ∧ e.2 ∈ T
  have eq : E.powerset.filter (fun F => D F ⊆ T) = A.powerset := by
    ext F
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨s,t⟩ e h
      exact mem_filter.mpr ⟨s h,t (mem_union_left _ (mem_image_of_mem _ h)),
        t (mem_union_right _ (mem_image_of_mem _ h))⟩
    · intro h
      refine ⟨h.trans (filter_subset _ _), ?_⟩
      intro x hx
      rcases mem_union.mp hx with h1|h2
      · obtain ⟨e,hm,rfl⟩ := mem_image.mp h1
        exact (mem_filter.mp (h hm)).2.1
      · obtain ⟨e,hm,rfl⟩ := mem_image.mp h2
        exact (mem_filter.mp (h hm)).2.2
  unfold wt
  rw [← sum_filter,eq,sum_powerset_neg_one_pow_card]

lemma edges (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    let E := (S ×ˢ S).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2
    (∑ F ∈ E.powerset, (-1:ℤ)^F.card *
      2^(S \ (F.image Prod.fst ∪ F.image Prod.snd)).card).toNat =
    (S.powerset.filter (fun T => ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)).card := by
  intro E
  rw [cancellation S E (filter_subset _ _),Int.toNat_natCast]
  congr 1
  apply filter_congr
  intro T hT
  have sub := mem_powerset.mp hT
  constructor
  · intro h x hx y hy adj
    have bad (u v : Fin n) (hu : u ∈ T) (hv : v ∈ T) (lt : u < v) (a : G.Adj u v) :
        False := by
      have hm : (u,v) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨sub hu,sub hv⟩,lt,a⟩
      exact notMem_empty (u,v) (h ▸ mem_filter.mpr ⟨hm,hu,hv⟩)
    rcases lt_or_gt_of_ne adj.ne with l|l
    · exact bad _ _ hx hy l adj
    exact bad _ _ hy hx l adj.symm
  · intro h
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨he,hu,hv⟩ := mem_filter.mp he
    exact h _ hu _ hv (mem_filter.mp he).2.2

/-- A coloring determines each subset of S by its intersections with
the color classes. Each of these intersections is independent. -/
lemma color_bound (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    2^S.card ≤
      (S.powerset.filter (fun T => ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)).card ^
        G.chromaticNumber.toNat := by
  let I := S.powerset.filter (fun T => ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)
  let c := G.chromaticNumber.toNat
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  let F := fun (A : Finset (Fin n)) (i : Fin c) => A.filter fun v => C v = i
  have sub (A) (h : A ∈ S.powerset) (i : Fin c) : F A i ∈ I := by
    refine mem_filter.mpr ⟨mem_powerset.mpr
      ((filter_subset _ _).trans (mem_powerset.mp h)),?_⟩
    intro x hx y hy adj
    exact C.valid adj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  let f : ↥(S.powerset) → (Fin c → ↥I) :=
    fun A i => ⟨F A.val i,sub _ A.property i⟩
  have inj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    ext x
    have eq : F A.val (C x) = F B.val (C x) :=
      congrArg Subtype.val (congrFun h (C x))
    simpa [F] using (show x ∈ F A.val (C x) ↔ x ∈ F B.val (C x) from by rw [eq])
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_powerset] using
    Fintype.card_le_of_injective f inj

/-- Encoding a set by a padded list costs at most log₂(n+1) bits per element. -/
lemma list_bound (I : Finset (Finset (Fin n))) (b : ℕ) (h : ∀ T ∈ I, T.card ≤ b) :
    I.card ≤ (n+1)^b := by
  let f : ↥I → Fin b → Option (Fin n) := fun T i => T.val.toList[i.val]?
  have spec (T : ↥I) (x : Fin n) : x ∈ T.val ↔ ∃ i, f T i = some x := by
    rw [← mem_toList, List.mem_iff_getElem?]
    constructor
    · rintro ⟨i,hi⟩
      have lt : i < b := by
        by_contra! hi'
        rw [List.getElem?_eq_none (by rw [length_toList]; exact (h _ T.property).trans hi')] at hi
        contradiction
      exact ⟨⟨i,lt⟩,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hi⟩
  have inj : Function.Injective f := by
    intro T U e
    apply Subtype.ext
    ext x
    rw [spec,spec,e]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

lemma large_independent (G : SimpleGraph (Fin n)) (k L : ℕ) (hl : n < 2^L)
    (S : Finset (Fin n))
    (h : 2^S.card ≤ (S.powerset.filter (fun T => ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)).card^k) :
    ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧ S.card ≤ (L*k)*T.card := by
  let I := S.powerset.filter (fun T => ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)
  have ne : I.Nonempty := ⟨∅, by simp [I]⟩
  obtain ⟨T,hT,hm⟩ := exists_max_image I Finset.card ne
  refine ⟨T,mem_powerset.mp (mem_filter.mp hT).1,(mem_filter.mp hT).2,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_⟩
  calc
    _ ≤ I.card^k := h
    _ ≤ ((2^L)^T.card)^k := Nat.pow_le_pow_left
      ((list_bound I _ hm).trans (Nat.pow_le_pow_left hl _)) _
    _ = _ := by rw [← pow_mul,← pow_mul]; ring_nf

/-- At most D new colors suffice to halve the remaining order.
The induction within each scale tracks D times the current size. -/
lemma greedy (G : SimpleGraph (Fin n)) (D : ℕ) (pos : 0 < D)
    (pick : ∀ S : Finset (Fin n), ∃ T ⊆ S,
      (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧ S.card ≤ D*T.card)
    (d : ℕ) (S : Finset (Fin n)) (hs : S.card < 2^d) :
    ∃ c : Fin n → ℕ, (∀ x ∈ S, c x < D*d) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  induction d generalizing S with
  | zero =>
    have eq : S = ∅ := card_eq_zero.mp (by simpa using hs)
    exact ⟨fun _ => 0, by simp [eq], by simp [eq]⟩
  | succ d ih =>
    have layer (t : ℕ) (U : Finset (Fin n)) (hu : D*U.card < D*2^d + t*2^d) :
        ∃ c : Fin n → ℕ, (∀ x ∈ U, c x < D*d+t) ∧
          ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x ≠ c y := by
      induction t generalizing U with
      | zero =>
        rw [zero_mul,add_zero] at hu
        exact ih U ((Nat.mul_lt_mul_left pos).mp hu)
      | succ t prev =>
        by_cases small : U.card < 2^d
        · obtain ⟨c,b,h⟩ := ih U small
          exact ⟨c,fun x hx => lt_of_lt_of_le (b x hx) (by omega),h⟩
        obtain ⟨T,sub,ind,big⟩ := pick U
        have lt : D*(U \ T).card < D*2^d + t*2^d := by
          have he := congrArg (D * ·) (card_sdiff_add_card_eq_card sub)
          rw [mul_add] at he
          rw [Nat.succ_mul] at hu
          omega
        obtain ⟨c,b,h⟩ := prev _ lt
        refine ⟨fun x => if x ∈ T then D*d+t else c x,?_,?_⟩
        · intro x hx
          dsimp only
          split
          · omega
          next hn => have := b x (mem_sdiff.mpr ⟨hx,hn⟩); omega
        · intro x hx y hy adj
          dsimp only
          by_cases xt : x ∈ T <;> by_cases yt : y ∈ T
          · exact (ind x xt y yt adj).elim
          · rw [if_pos xt, if_neg yt]
            exact (b y (mem_sdiff.mpr ⟨hy,yt⟩)).ne'
          · rw [if_neg xt, if_pos yt]
            exact (b x (mem_sdiff.mpr ⟨hx,xt⟩)).ne
          · rw [if_neg xt,if_neg yt]
            exact h _ (mem_sdiff.mpr ⟨hx,xt⟩) _ (mem_sdiff.mpr ⟨hy,yt⟩) adj
    rw [Nat.mul_succ]
    apply layer D S
    rw [pow_succ, mul_two] at hs
    simpa only [mul_add] using Nat.mul_lt_mul_of_pos_left hs pos

/-- Quantitative reverse implication. If every edge sum is too large,
then a coloring exists with L(Lk+1) colors whenever n < 2^L. -/
theorem reverse_bound (G : SimpleGraph (Fin n)) (k L : ℕ) (hl : n < 2^L)
    (h : ∀ S : Finset (Fin n),
      let E := (S ×ˢ S).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2
      2^S.card ≤ (∑ F ∈ E.powerset, (-1:ℤ)^F.card *
        2^(S \ (F.image Prod.fst ∪ F.image Prod.snd)).card).toNat^k) :
    G.chromaticNumber ≤ (↑((L*k+1)*L) : ℕ∞) := by
  obtain ⟨c,b,proper⟩ := greedy G (L*k+1) (by omega) (by
    intro S
    have hS := h S
    dsimp only at hS
    rw [edges] at hS
    obtain ⟨T,sub,ind,hT⟩ := large_independent G k L hl S hS
    exact ⟨T,sub,ind,hT.trans (Nat.mul_le_mul_right _ (by omega))⟩)
    L univ (by simpa)
  rw [chromaticNumber_le_iff_colorable]
  refine ⟨Coloring.mk (fun x => ⟨c x,b x (mem_univ _)⟩) ?_⟩
  intro x y adj he
  exact proper x (mem_univ _) y (mem_univ _) adj (congrArg Fin.val he)


lemma le_h (m : ℕ) (G : SimpleGraph (Fin n)) (hg : (m : ℕ∞) < G.egirth) :
    G.chromaticNumber.toNat ≤ Erdos626.h m n := by
  unfold Erdos626.h
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro c ⟨G', _, hc⟩
    have hle := G'.chromaticNumber_le_card
    rw [hc, Fintype.card_fin] at hle
    exact_mod_cast hle
  · refine ⟨G,hg,?_⟩
    exact (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) G.chromaticNumber_le_card)).symm

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H2 := by
  intro low high m odd h5 r hr
  have cert :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
      k^(r*(m + 1)) < n^(2*r-(m + 1)) →
      ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
        (m : ℕ∞) < G.egirth ∧
        (let E := (S ×ˢ S).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2
         (∑ F ∈ E.powerset, (-1:ℤ)^F.card *
           2^(S \ (F.image Prod.fst ∪ F.image Prod.snd)).card).toNat^k < 2^S.card) := by
    by_cases eq : m = 5
    · subst m
      exact low r hr
    obtain ⟨j,hj⟩ := odd
    exact high m ⟨j,hj⟩ (by omega) r hr
  obtain ⟨N,h⟩ := cert
  refine ⟨N,?_⟩
  intro n hn
  by_contra! fail
  obtain ⟨G,S,hg,hz⟩ := h n hn (Erdos626.h m n) fail
  dsimp only at hz
  rw [edges] at hz
  exact (not_le.mpr hz) ((color_bound G S).trans
    (Nat.pow_le_pow_right (card_pos.mpr ⟨∅,by simp⟩) (le_h m G hg)))

end OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R2
