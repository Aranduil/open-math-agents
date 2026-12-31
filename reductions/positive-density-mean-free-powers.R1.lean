import OMAStatements.S_positive_density_mean_free_powers

/-
Mean-free powers via a tilted corner
Mathematics and formalization by Astra (OpenAI Codex).
Computing resources by JohnnyHBomb.

For fixed k at least 3, write F_k(n) for the maximum size in
Conjecture 1.2 of Hisatsuga, Miyazaki, Pohoata and Yang,
Distinct sums and arithmetic means of powers, arXiv:2612.29376.
The positive-density conjecture itself is open here.

Unconditional quantitative result, WMean.explicit_rate.
Put G = 1+(k-sqrt k)/k^2, E = k^2/G, T = sqrt(2 log E log(kn)).
The proof gives, for all n at least 1,

 F_k(n) >= n exp(-T) / (C_k (1+T/(2 log E))^3),
 C_k = 2 (k+1)^7 (k(64(k+1)+5)+1) E.

In particular the coefficient of sqrt(log n) in the logarithmic
loss is sqrt(2 log E), strictly below 2 sqrt(log k) in their
Corollary 5.2. This also works for k = 2, where of course a linear
bound is known. WMean.power_bound is the exact integer version.
The angular parameter may be optimized separately at any finite
size. All estimates through the explicit real bound are formalized.

Method. Work in digit pairs modulo kP. From a square of side P,
cut away a thin right strip and a triangle with legs near P/k
and P/sqrt k at the upper left. Translate the top P/k of that
triangle to the right by P and repeat it k times vertically.
A downward wrap in the first coordinate of a modular mean would
force every input into the low polygon, where a separating linear
inequality rules it out. A weighted energy now controls distances
from the centre, using the second coordinate modulo P. The energy
shell and 2d successive powers of a multiplier give a finite
construction in any cyclic group of the indicated order. For
background on torus constructions for three-term progressions see
Elsholtz, Hunter, Proske and Sauermann, arXiv:2406.12290.
We use the lifting idea of Proposition 5.1 of the powers paper
with P a power of k+1. A secant identity handles the two lifts
and strict convexity entirely over the integers.

Reduction for positive density. H1 concerns only k+1 different
values on positive-density subsets. H2 concerns only repeated
values, on the whole set after discarding an arbitrarily small
fraction. In each case it suffices to cover all the relevant
solutions by O_k(n) pairs of different values, with the constant
in H2 also allowed to depend on the discarded fraction. A linear
count of solutions suffices but is not necessary. The proof is
a quantitative minimum-degree argument on the union of the two
pair sets. In H2, cancelling occurrences of the centre leaves
an equation in at most k distinct values, independent of H1.
The separate finite bound above uses neither open hypothesis.
-/

namespace OMA.R_positive_density_mean_free_powers_R1

open Finset

namespace WMean

/- Scale the two coordinates by P. In the square of side P, remove the
top-left triangle and a thin vertical strip. Lift the top strip of the triangle
in the first coordinate and make k copies in the second coordinate.
A modular average can now only wrap in one direction in the first
coordinate. This is the input to the energy inequality. -/

theorem sum_below {k u : ℕ} (hk : 0 < k) {v : Fin k → ℕ}
    (h : ∀ i, v i < u) : ∑ i, v i < k*u := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_lt_sum_of_nonempty (univ_nonempty) (f := v) (g := fun _ => u) (fun i _ => h i)

theorem low_total {k P : ℕ} (hk : 0 < k) {v : Fin k → ℕ} {b : ℕ}
    (h : ∀ i, v i < P) (hy : (∑ i, v i) ≡ k*b [MOD k*P]) :
    ∑ i, v i = k*(b%P) := by
  have he : ∑ i, v i = k*b%(k*P) :=
    (Nat.mod_eq_of_lt (sum_below hk h)).symm.trans hy
  rw [he,Nat.mul_mod_mul_left]

theorem no_down {k P L H α β : ℕ} {s t : Fin k → ℕ} {a b : ℕ}
    (hk : 0 < k) (_hp : 0 < P) (hl : k*L ≤ P)
    (hs : ∀ i, ((s i)+H < P ∧ (t i) < P ∧ β*(t i)+α*L < β*P+α*(s i)) ∨
      (P ≤ (s i) ∧ (s i) < P+L ∧ P ≤ (t i)%P+L ∧
        β*P+α*(s i) ≤ α*P+β*((t i)%P)+α*L ∧ (t i) < k*P))
    (ha : (a+H < P ∧ b < P ∧ β*b+α*L < β*P+α*a) ∨
      (P ≤ a ∧ a < P+L ∧ P ≤ b%P+L ∧
        β*P+α*a ≤ α*P+β*(b%P)+α*L ∧ b < k*P))
    (hx : (∑ i, s i) ≡ k*a [MOD k*P])
    (hy : (∑ i, t i) ≡ k*b [MOD k*P]) :
    k*a ≤ ∑ i, s i := by
  by_contra! hn
  have h₀ := hx.add_le_of_lt hn
  have h₁ : P ≤ a := Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans h₀) hk
  have hab := ha.resolve_left (by rintro ⟨h,-⟩; omega)
  have h₂ := Nat.mul_lt_mul_of_pos_left hab.2.1 hk
  rw [mul_add] at h₂
  have small : ∀ i, s i < P := by
    intro i
    have h := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hlow (i : Fin k) := (hs i).resolve_right (fun h => (small i).not_ge h.1)
  have he := low_total hk (fun i => (hlow i).2.1) hy
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have ht := sum_lt_sum_of_nonempty (univ_nonempty) (f := fun i => β*t i+α*L)
    (g := fun i => β*P+α*s i) (fun i _ => (hlow i).2.2)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,he] at ht
  have hw := Nat.mul_le_mul_left k hab.2.2.2.1
  have hle := Nat.mul_le_mul_left α h₀
  nlinarith only [ht,hw,hle]

theorem high_total {k P L : ℕ} (hk : 0 < k) (hp : 0 < P) (hl : k*L ≤ P)
    {t : Fin k → ℕ} {b : ℕ} (hv : ∀ i, P ≤ t i%P+L) (hb : P ≤ b%P+L)
    (hy : (∑ i, t i) ≡ k*b [MOD k*P]) :
    (∑ i, t i%P) = k*(b%P) := by
  have h₀ : (∑ i, t i%P) ≡ k*(b%P) [MOD P] := by
    have h : (∑ i, t i%P) ≡ (∑ i, t i) [MOD P] :=
      Nat.ModEq.sum (fun i _ => Nat.mod_modEq _ _)
    exact h.trans ((hy.of_mul_left k).trans ((Nat.mod_modEq b P).mul_left k).symm)
  have ha := sum_below hk (fun i => Nat.mod_lt (t i) hp)
  have hc := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt b hp) hk
  have h₁ := sum_le_sum (s := univ) (f := fun _ => P) (g := fun i => t i%P+L)
    (fun i _ => hv i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₁
  have h₂ := Nat.mul_le_mul_left k hb
  rw [mul_add] at h₂
  exact le_antisymm (h₀.le_of_lt_add (by omega)) (h₀.symm.le_of_lt_add (by omega))


theorem dist_balance (x a : ℕ) :
    (Nat.dist x a)^2+2*a*x = x^2+a^2 := by
  rcases le_total x a with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    have hh := Nat.sub_add_cancel h
    nlinarith
  · rw [Nat.dist_eq_sub_of_le_right h]
    have hh := Nat.sub_add_cancel h
    nlinarith

theorem variation {k a : ℕ} {s : Fin k → ℕ} (h : k*a ≤ ∑ i, s i) (j : Fin k) :
    k*a^2 + (Nat.dist (s j) a)^2 ≤ ∑ i, (s i)^2 := by
  have h₀ := sum_congr (show (univ : Finset (Fin k)) = univ from rfl) (fun i _ => dist_balance (s i) a)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum] at h₀
  have h₁ := single_le_sum (f := fun i => (Nat.dist (s i) a)^2)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  nlinarith [Nat.mul_le_mul_left (2*a) h]

theorem residue_close {k P L H α β : ℕ} {s t : Fin k → ℕ} {a b : ℕ}
    (hk : 0 < k) (hp : 0 < P) (hl : k*L ≤ P)
    (hs : ∀ i, ((s i)+H < P ∧ (t i) < P ∧ β*(t i)+α*L < β*P+α*(s i)) ∨
      (P ≤ (s i) ∧ (s i) < P+L ∧ P ≤ (t i)%P+L ∧
        β*P+α*(s i) ≤ α*P+β*((t i)%P)+α*L ∧ (t i) < k*P))
    (ha : (a+H < P ∧ b < P ∧ β*b+α*L < β*P+α*a) ∨
      (P ≤ a ∧ a < P+L ∧ P ≤ b%P+L ∧
        β*P+α*a ≤ α*P+β*(b%P)+α*L ∧ b < k*P))
    (hy : (∑ i, t i) ≡ k*b [MOD k*P])
    (h : ∀ i, Nat.dist (s i) a < H) :
    (∑ i, t i%P) = k*(b%P) := by
  rcases ha with ha|ha
  · have ht (i : Fin k) : t i < P := by
      have hi := h i
      rw [Nat.dist_eq_max_sub_min] at hi
      have hj := ha.1
      exact ((hs i).resolve_right (by rintro ⟨hle,-⟩; omega)).2.1
    simp only [Nat.mod_eq_of_lt (ht _)]
    exact low_total hk ht hy
  · apply high_total hk hp hl _ ha.2.2.1 hy
    intro i
    have hi := h i
    rw [Nat.dist_eq_max_sub_min] at hi
    have hj := ha.1
    have hh := (hs i).resolve_left (by rintro ⟨hle,-⟩; omega)
    exact hh.2.2.1

end WMean

namespace WMean

theorem fold_energy {k P L H α β : ℕ} {s t : Fin k → ℕ} {a b : ℕ}
    (hk : 0 < k) (hp : 0 < P) (hl : k*L ≤ P)
    (hs : ∀ i, ((s i)+H < P ∧ (t i) < P ∧ β*(t i)+α*L < β*P+α*(s i)) ∨
      (P ≤ (s i) ∧ (s i) < P+L ∧ P ≤ (t i)%P+L ∧
        β*P+α*(s i) ≤ α*P+β*((t i)%P)+α*L ∧ (t i) < k*P))
    (ha : (a+H < P ∧ b < P ∧ β*b+α*L < β*P+α*a) ∨
      (P ≤ a ∧ a < P+L ∧ P ≤ b%P+L ∧
        β*P+α*a ≤ α*P+β*(b%P)+α*L ∧ b < k*P))
    (hx : (∑ i, s i) ≡ k*a [MOD k*P])
    (hy : (∑ i, t i) ≡ k*b [MOD k*P])
    {w : ℕ} (hw : (k+1)*P^2 ≤ w*H^2) (j : Fin k) :
    k*((w+1)*a^2+(b%P)^2)+(Nat.dist (s j) a)^2+(Nat.dist (t j%P) (b%P))^2 ≤
      ∑ i, ((w+1)*(s i)^2+(t i%P)^2) := by
  have h₀ := no_down hk hp hl hs ha hx hy
  have hv := variation h₀ j
  rw [sum_add_distrib,← mul_sum]
  by_cases h : ∀ i, Nat.dist (s i) a < H
  · have hh := residue_close hk hp hl hs ha hy h
    have ht := variation (s := fun i => t i%P) hh.ge j
    nlinarith [Nat.mul_le_mul_left w (le_trans (Nat.le_add_right _ _) hv)]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hs' := Nat.mul_le_mul_left w (variation h₀ i)
    have hg := hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))
    have hb := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.mod_lt b hp).le 2)
    have hd : Nat.dist (t j%P) (b%P) ≤ P := by
      have h₁ := Nat.mod_lt (t j) hp
      have h₂ := Nat.mod_lt b hp
      rw [Nat.dist_eq_max_sub_min]
      omega
    nlinarith [Nat.pow_le_pow_left hd 2, Nat.zero_le (∑ i, (t i%P)^2)]

theorem fold_cost_bounded {k P L H α β w s t : ℕ}
    (hk : 0 < k) (hp : 0 < P) (hl : k*L ≤ P)
    (hs : (s+H < P ∧ t < P ∧ β*t+α*L < β*P+α*s) ∨
      (P ≤ s ∧ s < P+L ∧ P ≤ t%P+L ∧
        β*P+α*s ≤ α*P+β*(t%P)+α*L ∧ t < k*P)) :
    (w+1)*s^2+(t%P)^2 ≤ (4*w+5)*P^2 := by
  have ht := Nat.mod_lt t hp
  have h₀ : L ≤ P := (Nat.le_mul_of_pos_left L hk).trans hl
  have h₁ : s ≤ 2*P := by omega
  have h₂ := Nat.mul_le_mul_left (w+1) (Nat.pow_le_pow_left h₁ 2)
  nlinarith [Nat.pow_le_pow_left ht.le 2]

end WMean

namespace WMean

theorem strip_iff {L P s t α β h : ℕ} (hb : 0 < β) (ht : t < P) :
    (P ≤ t+h ∧ β*P+α*s ≤ β*t+α*L) ↔
      s < L ∧ P-1-t < min h (α*(L-s)/β) := by
  have hh : P-1-t+1=P-t := by omega
  rw [lt_min_iff,Nat.lt_iff_add_one_le (m := P-1-t) (n := α*(L-s)/β),hh,Nat.le_div_iff_mul_le hb,
    Nat.sub_mul,Nat.mul_sub,mul_comm P β,mul_comm t β]
  have hlt := Nat.mul_lt_mul_of_pos_left ht hb
  constructor
  · rintro ⟨h₁,h₂⟩
    have hl : s < L := by
      by_contra! h
      have := Nat.mul_le_mul_left α h
      omega
    omega
  · omega

theorem tri_card {L H P h α β : ℕ} (hl : L+H ≤ P) (hb : 0 < β) (hh : h ≤ P) :
    ((range (P-H) ×ˢ range P).filter
      (fun x => P ≤ x.2+h ∧ β*P+α*x.1 ≤ β*x.2+α*L)).card = (∑ j ∈ range L, min h (α*(L-j)/β)) := by
  let X := (range L).sigma (fun j => range (min h (α*(L-j)/β)))
  refine Eq.trans (b := X.card) ?_ ?_
  · refine card_bij' (fun x _ => ⟨x.1,P-1-x.2⟩) (fun y _ => (y.1,P-1-y.2)) ?_ ?_ ?_ ?_
    · rintro ⟨s,t⟩ ha
      simp only [X,mem_filter,mem_product,mem_sigma,mem_range] at ha ⊢
      exact (strip_iff hb ha.1.2).mp ha.2
    · rintro ⟨s,t⟩ ha
      simp only [X,mem_filter,mem_product,mem_sigma,mem_range] at ha ⊢
      refine ⟨⟨by omega,by omega⟩,(strip_iff hb (by omega : P-1-t < P)).mpr ?_⟩
      rw [show P-1-(P-1-t)=t by omega]
      exact ha
    · rintro ⟨s,t⟩ ha
      simp only [mem_filter,mem_product,mem_range] at ha
      change (s,P-1-(P-1-t)) = (s,t)
      rw [show P-1-(P-1-t)=t by omega]
    · rintro ⟨s,t⟩ ha
      simp only [X,mem_sigma,mem_range] at ha
      change (⟨s,P-1-(P-1-t)⟩ : Σ _ : ℕ, ℕ) = ⟨s,t⟩
      rw [show P-1-(P-1-t)=t by omega]
  · simp only [X,card_sigma,card_range]

theorem fold_block {k P L H α β : ℕ} (hk : 2 ≤ k) (hp : 0 < P) (hl : L+H ≤ P) (hb : 0 < β) :
    ∃ U : Finset (ℕ × ℕ), U.card = (P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/β))+k*(∑ j ∈ range L, min L (α*(L-j)/β)) ∧
      (∀ x ∈ U, x.1 < k*P ∧ x.2 < k*P) ∧
      ∀ x ∈ U, (x.1+H < P ∧ x.2 < P ∧ β*x.2+α*L < β*P+α*x.1) ∨
      (P ≤ x.1 ∧ x.1 < P+L ∧ P ≤ x.2%P+L ∧
        β*P+α*x.1 ≤ α*P+β*(x.2%P)+α*L ∧ x.2 < k*P) := by
  let R := range (P-H) ×ˢ range P
  let T := ((range (P-H) ×ˢ range P).filter
      (fun x => P ≤ x.2+L ∧ β*P+α*x.1 ≤ β*x.2+α*L))
  let T₀ := ((range (P-H) ×ˢ range P).filter
      (fun x => P ≤ x.2+P ∧ β*P+α*x.1 ≤ β*x.2+α*L))
  let add (v : (ℕ × ℕ) × ℕ) := (P+v.1.1,v.1.2+P*v.2)
  let V := (T ×ˢ range k).image add
  have hcard : T.card = (∑ j ∈ range L, min L (α*(L-j)/β)) := tri_card hl hb (by omega)
  have hcard₀ : T₀.card = (∑ j ∈ range L, min P (α*(L-j)/β)) := tri_card hl hb le_rfl
  have ht₀ : T₀ ⊆ R := filter_subset _ _
  have hT : T ⊆ R := filter_subset _ _
  have h₀ (x : ℕ × ℕ) (hx : x ∈ R) : x.1 < P-H ∧ x.2 < P :=
    ⟨mem_range.mp (mem_product.mp hx).1,mem_range.mp (mem_product.mp hx).2⟩
  have hr (v : (ℕ × ℕ) × ℕ) (hv : v ∈ T ×ˢ range k) :
      (add v).2/P = v.2 ∧ (add v).2%P = v.1.2 :=
    (Nat.div_mod_unique hp).mpr ⟨rfl,(h₀ _ (hT (mem_product.mp hv).1)).2⟩
  have hinj : Set.InjOn add (↑(T ×ˢ range k) : Set ((ℕ × ℕ) × ℕ)) := by
    intro v hv u hu heq
    have hh := hr _ hv
    rw [heq] at hh
    exact Prod.ext (Prod.ext (Nat.add_left_cancel (congrArg Prod.fst heq))
      (hh.2.symm.trans (hr _ hu).2)) (hh.1.symm.trans (hr _ hu).1)
  have hd : Disjoint (R \ T₀) V := by
    rw [disjoint_left]
    intro x hx hv
    obtain ⟨v,-,rfl⟩ := mem_image.mp hv
    have hh := (h₀ _ (mem_sdiff.mp hx).1).1
    change P+v.1.1 < P-H at hh
    omega
  have hv (x : ℕ × ℕ) (hx : x ∈ V) :
      P ≤ x.1 ∧ x.1 < P+L ∧ P ≤ x.2%P+L ∧
        β*P+α*x.1 ≤ α*P+β*(x.2%P)+α*L ∧ x.2 < k*P := by
    obtain ⟨v,hh,rfl⟩ := mem_image.mp hx
    have hs := (mem_filter.mp (mem_product.mp hh).1).2
    have hb' := h₀ _ (hT (mem_product.mp hh).1)
    have hc := (strip_iff hb hb'.2).mp hs
    rw [(hr v hh).2,← Nat.div_lt_iff_lt_mul hp,(hr v hh).1]
    change P ≤ P+v.1.1 ∧ P+v.1.1 < P+L ∧ _ ∧ β*P+α*(P+v.1.1) ≤ _ ∧ _
    rw [mul_add]
    exact ⟨by omega,by omega,hs.1,by omega,mem_range.mp (mem_product.mp hh).2⟩
  refine ⟨(R \ T₀) ∪ V,?_,?_,?_⟩
  · rw [card_union_of_disjoint hd,show V.card = T.card*k by
        unfold V; rw [card_image_of_injOn hinj,card_product,card_range]]
    rw [card_sdiff_of_subset ht₀,hcard₀,hcard,mul_comm _ k]
    simp only [R,card_product,card_range]
  · intro x hx
    have h₂ := Nat.mul_le_mul_right P hk
    rcases mem_union.mp hx with hx|hx
    · have := h₀ _ (mem_sdiff.mp hx).1
      omega
    · have := hv _ hx
      have := Nat.mod_lt x.2 hp
      omega
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hr',hnt⟩ := mem_sdiff.mp hx
      have hh := h₀ _ hr'
      exact Or.inl ⟨by omega,hh.2,lt_of_not_ge
        (fun h => hnt (mem_filter.mpr ⟨hr',by omega,h⟩))⟩
    exact Or.inr (hv _ hx)

end WMean

namespace WMean

theorem rich_fiber {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) (ht : T.Nonempty) :
    ∃ y ∈ T, S.card ≤ T.card*(S.filter fun x => f x = y).card := by
  obtain ⟨y,hy,h⟩ := exists_max_image T (fun z => (S.filter fun x => f x = z).card) ht
  refine ⟨y,hy,?_⟩
  have he := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  have hh := sum_le_sum (s := T) h
  rw [he,sum_const,smul_eq_mul] at hh
  exact hh

theorem many_roots (k n : ℕ) (hn : 0 < n) :
    ∃ X : Finset ℕ, n ≤ (k+1)*X.card ∧
      ∀ x ∈ X, (1 ≤ x ∧ x ≤ n) ∧ x ≡ 1 [MOD k+1] := by
  let R := range ((n-1)/(k+1)+1)
  let f (i : ℕ) := 1+(k+1)*i
  have hf : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k+1) (Nat.add_left_cancel h)
  have ht := Nat.lt_div_mul_add (a := n-1) (show 0 < k+1 by omega)
  refine ⟨R.image f,?_,?_⟩
  · rw [card_image_of_injective _ hf,show R.card=(n-1)/(k+1)+1 by simp [R],
      mul_add,mul_one,mul_comm (k+1)]
    omega
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hl := (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mp
    (Nat.lt_succ_iff.mp (mem_range.mp hi))
  unfold f
  rw [mul_comm] at hl
  exact ⟨⟨by omega,by omega⟩,Nat.add_mul_mod_self_left _ _ _⟩

end WMean

namespace WMean

theorem phase_mean {k P c : ℕ} {s v : Fin k → ℕ} {a u : ℕ}
    (h : ∀ i, s i+k*(c*v i) ≡ a+k*(c*u) [MOD k*P])
    (he : (∑ i, v i) ≡ k*u [MOD P]) :
    (∑ i, s i) ≡ k*a [MOD k*P] := by
  have h₁ := Nat.ModEq.sum (s := univ) (f := fun i => s i+k*(c*v i)) (g := fun _ => a+k*(c*u))
    (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_add,mul_left_comm k c u] at h₁
  exact Nat.ModEq.add_right_cancel ((he.mul_left c).mul_left' k) h₁

theorem dist_mod {Q a b : ℕ} (h : a ≡ b [MOD Q]) (hd : Nat.dist a b < Q) :
    a = b := by
  rw [Nat.dist_eq_max_sub_min] at hd
  exact le_antisymm (h.le_of_lt_add (by omega)) (h.symm.le_of_lt_add (by omega))

theorem lift_phase {Q P k m a b r s u v : ℕ} (_hk : 0 < k) (hm : 0 < m)
    (hp : P = m*Q)
    (ha : r ≡ a [MOD P]) (hb : s ≡ b [MOD P])
    (he : a+k*u ≡ b+k*v [MOD k*P])
    (hd : Nat.dist r s < Q) (h : m*u ≡ m*v [MOD P]) :
    k*u ≡ k*v [MOD P] := by
  have hq : Q ∣ P := by rw [hp]; exact dvd_mul_left _ _
  have hu : u ≡ v [MOD Q] := Nat.ModEq.mul_left_cancel' hm.ne' (by rw [← hp]; exact h)
  have hab : a ≡ b [MOD Q] := Nat.ModEq.add_right_cancel (hu.mul_left k)
    (he.of_dvd (hq.trans (dvd_mul_left _ _)))
  have hrs : r ≡ s [MOD Q] := (ha.of_dvd hq).trans (hab.trans (hb.symm.of_dvd hq))
  have h₀ : a ≡ b [MOD P] := ha.symm.trans ((dist_mod hrs hd) ▸ hb)
  exact Nat.ModEq.add_left_cancel h₀ (he.of_mul_left k)

theorem recover {d k P m Q x y : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hp : P = m*Q) (he : P = m^(2*d)) (hc : Nat.Coprime P k)
    {z z' : Fin d → ℕ × ℕ}
    (hph : (fun i : Fin d =>
      (((z i).1+k*(m^(2*i.val)*x))%(k*P),
        ((z i).2+k*(m^(2*i.val+1)*x))%(k*P))) =
      (fun i : Fin d =>
      (((z' i).1+k*(m^(2*i.val)*y))%(k*P),
        ((z' i).2+k*(m^(2*i.val+1)*y))%(k*P))))
    (hnear : ∀ i, Nat.dist (z i).1 (z' i).1 < Q ∧
      Nat.dist ((z i).2%P) ((z' i).2%P) < Q) :
    x ≡ y [MOD P] := by
  let A (j : ℕ) := m^j*x ≡ m^j*y [MOD P]
  have ht : A (2*d) := by
    unfold A
    rw [← he]
    exact Nat.ModEq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have step (j : ℕ) (hj : j < 2*d) (_ : 0 ≤ j) (h : A (j+1)) : A j := by
    let i : Fin d := ⟨j/2,by omega⟩
    have hi := congrFun hph i
    have heq : j = 2*i.val ∨ j = 2*i.val+1 := by unfold i; simp; omega
    unfold A at *
    rw [pow_succ',mul_assoc,mul_assoc] at h
    apply Nat.ModEq.cancel_left_of_coprime hc
    rcases heq with hj'|hj'
    · have hx : (z i).1+k*(m^j*x) ≡ (z' i).1+k*(m^j*y) [MOD k*P] := by
        have hx := congrArg Prod.fst hi
        dsimp only at hx
        rw [← hj'] at hx
        exact hx
      exact lift_phase hk hm hp (Nat.ModEq.refl _) (Nat.ModEq.refl _) hx (hnear i).1 h
    · have hx : (z i).2+k*(m^j*x) ≡ (z' i).2+k*(m^j*y) [MOD k*P] := by
        have hx := congrArg Prod.snd hi
        dsimp only at hx
        rw [← hj'] at hx
        exact hx
      exact lift_phase hk hm hp (Nat.mod_modEq _ _) (Nat.mod_modEq _ _) hx (hnear i).2 h
  have h₀ := Nat.decreasingInduction' (P := A) step (Nat.zero_le _) ht
  simpa only [A,pow_zero,one_mul] using h₀

end WMean

namespace WMean

theorem shell_close {Q k : ℕ} (hk : 0 < k) (hq : 0 < Q) {E : Fin k → ℕ} {e : ℕ}
    (h : ∀ i, k*E i/Q^2 = k*e/Q^2) :
    (∑ i, E i) < k*e+Q^2 := by
  have hv (i : Fin k) : k*E i < k*e+Q^2 := by
    have h₁ := Nat.lt_div_mul_add (a := k*E i) (show 0 < Q^2 by positivity)
    rw [h i] at h₁
    exact h₁.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have h₂ := sum_below hk hv
  rw [← mul_sum] at h₂
  exact Nat.lt_of_mul_lt_mul_left h₂

theorem all_close {k d Q : ℕ} {g : (Fin d → ℕ × ℕ) → ℕ}
    {z : Fin k → Fin d → ℕ × ℕ} {y : Fin d → ℕ × ℕ} {f : ℕ × ℕ → ℕ}
    (hg : ∀ v, g v = ∑ i, f (v i))
    (hs : (∑ j, g (z j)) < k*g y+Q^2) {b : Fin d → ℕ}
    (hc : ∀ i, k*f (y i)+(b i)^2 ≤ ∑ j, f (z j i)) :
    ∀ i, b i < Q := by
  have h := sum_le_sum (s := univ) (fun i _ => hc i)
  rw [sum_add_distrib,← mul_sum,sum_comm (s := univ) (t := univ) (f := fun i j => f (z j i))] at h
  simp_rw [hg] at hs
  intro i
  have ht := single_le_sum (f := fun i => (b i)^2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_contra! hle
  have := Nat.pow_le_pow_left hle 2
  omega

set_option maxHeartbeats 850000 in
theorem same_shell {d k P m Q L H α β w : ℕ}
    (hk : 0 < k) (hp : 0 < P) (hl : k*L ≤ P)
    (hw : (k+1)*P^2 ≤ w*H^2) (hm : 0 < m) (hq : 0 < Q)
    (hpq : P = m*Q) (he : P = m^(2*d)) (hc : Nat.Coprime P k)
    {v : Fin k → ℕ} {u : ℕ} {z : Fin k → Fin d → ℕ × ℕ} {y : Fin d → ℕ × ℕ}
    {E : (Fin d → ℕ × ℕ) → ℕ}
    (hE : ∀ v, E v = ∑ i, ((w+1)*(v i).1^2+((v i).2%P)^2))
    (hz : ∀ j i, ((z j i).1+H < P ∧ (z j i).2 < P ∧ β*(z j i).2+α*L < β*P+α*(z j i).1) ∨
      (P ≤ (z j i).1 ∧ (z j i).1 < P+L ∧ P ≤ (z j i).2%P+L ∧
        β*P+α*(z j i).1 ≤ α*P+β*((z j i).2%P)+α*L ∧ (z j i).2 < k*P))
    (hy : ∀ i, ((y i).1+H < P ∧ (y i).2 < P ∧ β*(y i).2+α*L < β*P+α*(y i).1) ∨
      (P ≤ (y i).1 ∧ (y i).1 < P+L ∧ P ≤ (y i).2%P+L ∧
        β*P+α*(y i).1 ≤ α*P+β*((y i).2%P)+α*L ∧ (y i).2 < k*P))
    (hph : ∀ j, (fun i : Fin d =>
      (((z j i).1+k*(m^(2*i.val)*(v j)))%(k*P),
        ((z j i).2+k*(m^(2*i.val+1)*(v j)))%(k*P))) =
      (fun i : Fin d =>
      (((y i).1+k*(m^(2*i.val)*u))%(k*P),
        ((y i).2+k*(m^(2*i.val+1)*u))%(k*P))))
    (hs : ∀ j, k*E (z j)/Q^2 = k*E y/Q^2)
    (hmean : (∑ j, v j) ≡ k*u [MOD P]) :
    ∀ j, v j ≡ u [MOD P] := by
  have htotal := shell_close hk hq (E := fun j => E (z j)) hs
  intro j
  have hlocal (i : Fin d) :
      k*((w+1)*(y i).1^2+((y i).2%P)^2) +
          (Nat.dist (z j i).1 (y i).1)^2 + (Nat.dist ((z j i).2%P) ((y i).2%P))^2 ≤
        ∑ r, ((w+1)*(z r i).1^2 + ((z r i).2%P)^2) := by
    apply fold_energy (s := fun r => (z r i).1) (t := fun r => (z r i).2)
      hk hp hl (fun r => hz r i) (hy i) _ _ hw j
    · apply phase_mean (c := m^(2*i.val)) _ hmean
      intro r
      exact congrArg Prod.fst (congrFun (hph r) i)
    · apply phase_mean (c := m^(2*i.val+1)) _ hmean
      intro r
      exact congrArg Prod.snd (congrFun (hph r) i)
  have h₁ := all_close (z := z) (y := y) (f := (fun u : ℕ × ℕ => (w+1)*u.1^2 + (u.2%P)^2))
    (b := fun i => Nat.dist (z j i).1 (y i).1) hE htotal
    (fun i => (Nat.le_add_right _ _).trans (hlocal i))
  have h₂ := all_close (z := z) (y := y) (f := (fun u : ℕ × ℕ => (w+1)*u.1^2 + (u.2%P)^2))
    (b := fun i => Nat.dist ((z j i).2%P) ((y i).2%P)) hE htotal
    (fun i => by have := hlocal i; omega)
  exact recover hk hm hpq he hc (hph j) (fun i => ⟨h₁ i,h₂ i⟩)

end WMean

namespace WMean

theorem secant (x y t : ℕ) :
    ∃ D : ℕ, x^(t+1) + D*y = y^(t+1) + D*x ∧
      (∀ q : ℕ, x ≡ y [MOD q] → D ≡ (t+1)*y^t [MOD q]) ∧
      (x ≤ y → D ≤ (t+1)*y^t) ∧ (y ≤ x → (t+1)*y^t ≤ D) ∧
      (0 < t → x < y → D < (t+1)*y^t) ∧
      (0 < t → y < x → (t+1)*y^t < D) := by
  induction t with
  | zero =>
    refine ⟨1,?_,?_⟩
    · simp [add_comm]
    simp [Nat.ModEq.refl]
  | succ t ih =>
    obtain ⟨D,he,hm,hl,hr,-,-⟩ := ih
    have hh : (t+1+1)*y^(t+1) = y^(t+1)+((t+1)*y^t)*y := by ring
    refine ⟨x^(t+1)+D*y,?_,?_⟩
    · linear_combination y * he
    rw [hh]
    refine ⟨fun q h => (h.pow _).add ((hm q h).mul_right y),
      fun h => Nat.add_le_add (Nat.pow_le_pow_left h _) (Nat.mul_le_mul_right _ (hl h)),
      fun h => Nat.add_le_add (Nat.pow_le_pow_left h _) (Nat.mul_le_mul_right _ (hr h)),
      fun _ h => add_lt_add_of_lt_of_le (Nat.pow_lt_pow_left h (by omega))
        (Nat.mul_le_mul_right _ (hl h.le)),
      fun _ h => add_lt_add_of_lt_of_le (Nat.pow_lt_pow_left h (by omega))
        (Nat.mul_le_mul_right _ (hr h.le))⟩

theorem tangent_strict {x y t : ℕ} (ht : 0 < t) (hne : x ≠ y) :
    y^(t+1)+(t+1)*y^t*x < x^(t+1)+(t+1)*y^t*y := by
  obtain ⟨D,he,-,-,-,h₁,h₂⟩ := secant x y t
  rcases lt_or_gt_of_ne hne with h|h
  · zify at he h ⊢
    have hd := h₁ ht (by omega)
    zify at hd
    nlinarith only [he,mul_pos (sub_pos.mpr h) (sub_pos.mpr hd)]
  · zify at he h ⊢
    have hd := h₂ ht (by omega)
    zify at hd
    nlinarith only [he,mul_pos (sub_pos.mpr h) (sub_pos.mpr hd)]

theorem square_mod {x y t P : ℕ} (h : x ≡ y [MOD P]) :
    x^(t+1)+(t+1)*y^t*y ≡ y^(t+1)+(t+1)*y^t*x [MOD P^2] := by
  obtain ⟨D,he,hm,-⟩ := secant x y t
  have hd := mul_dvd_mul (Nat.modEq_iff_dvd.mp h) (Nat.modEq_iff_dvd.mp (hm P h))
  rw [Nat.modEq_iff_dvd]
  zify at he
  push_cast at hd ⊢
  rw [sq (P:ℤ)]
  apply dvd_neg.mp
  convert hd using 1
  linear_combination he

theorem cancel_power {x y t b : ℕ} (hx : x ≡ 1 [MOD t+1+1])
    (hy : y ≡ 1 [MOD t+1+1]) (heq : x^(t+1) ≡ y^(t+1) [MOD (t+1+1)^b]) :
    x ≡ y [MOD (t+1+1)^b] := by
  obtain ⟨D,he,hm,-⟩ := secant x y t
  have hd := (hm _ (hx.trans hy.symm)).trans ((hy.pow t).mul_left (t+1))
  rw [one_pow,mul_one] at hd
  have hcop : Nat.Coprime D (t+1+1) := by
    unfold Nat.Coprime
    rw [hd.gcd_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  apply Nat.ModEq.cancel_left_of_coprime ((hcop.symm).pow_left b)
  apply Nat.ModEq.add_left_cancel heq.symm
  rw [← he]

end WMean

namespace WMean

theorem strict_sum {t : ℕ} (ht : 0 < t) {x : Fin (t+1) → ℕ} {y : ℕ}
    (h : ∑ i, x i = (t+1)*y)
    (hm : ∑ i, (x i)^(t+1) = (t+1)*y^(t+1)) : ∀ i, x i = y := by
  intro i
  by_contra hne
  have hb (j : Fin (t+1)) (_ : j ∈ (univ : Finset (Fin (t+1)))) :
      y^(t+1)+(t+1)*y^t*x j ≤ (x j)^(t+1)+(t+1)*y^t*y := by
    by_cases he : x j = y
    · rw [he]
    exact (tangent_strict ht he).le
  have hh := sum_lt_sum hb ⟨i,mem_univ i,tangent_strict ht hne⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,h,hm,sum_const,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul] at hh
  nlinarith

theorem lift_mean {k b n P : ℕ} (hk : 2 ≤ k) (hp : P = (k+1)^b)
    (hn : k*n ≤ P^2) {x : Fin k → ℕ} {y : ℕ}
    (hx : ∀ i, (1 ≤ x i ∧ x i ≤ n) ∧ x i ≡ 1 [MOD k+1])
    (hy : (1 ≤ y ∧ y ≤ n) ∧ y ≡ 1 [MOD k+1])
    (he : ∑ i, (x i)^k = k*y^k)
    (hph : ∀ i, (x i)^k ≡ y^k [MOD P]) : ∀ i, x i = y := by
  cases k with
  | zero => omega
  | succ t =>
    have hm (i : Fin (t+1)) : x i ≡ y [MOD P] := by
      rw [hp] at hph ⊢
      exact cancel_power (hx i).2 hy.2 (hph i)
    let c := (t+1)*y^t
    have hh := Nat.ModEq.sum (s := univ)
      (f := fun i => (x i)^(t+1)+c*y) (g := fun i => y^(t+1)+c*x i)
      (fun i _ => square_mod (t := t) (hm i))
    rw [sum_add_distrib,sum_add_distrib,he,sum_const,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,smul_eq_mul,← mul_sum,mul_left_comm (t+1) c y] at hh
    have hcy : Nat.Coprime y (t+1+1) := by
      unfold Nat.Coprime
      rw [hy.2.gcd_eq]
      simp
    have hct : Nat.Coprime (t+1) (t+1+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hc : Nat.Coprime (P^2) c := by
      rw [hp]
      exact ((hct.symm.mul_right (hcy.symm.pow_right t)).pow_left b).pow_left 2
    have hr := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hh)
    have h₀ := sum_le_card_nsmul univ (fun i => x i) n (fun i _ => (hx i).1.2)
    rw [card_univ,Fintype.card_fin,smul_eq_mul] at h₀
    have h₁ := Nat.mul_le_mul_left (t+1) hy.1.2
    have h₂ := sum_pos (s := univ) (f := fun i => x i) (fun i _ => (hx i).1.1) univ_nonempty
    have h₃ : 0 < (t+1)*y := Nat.mul_pos (by omega) hy.1.1
    exact strict_sum (by omega) (le_antisymm (hr.symm.le_of_lt_add (by omega))
      (hr.le_of_lt_add (by omega))) he

end WMean

namespace WMean

theorem project_unique {d k P m : ℕ} (U : Finset (ℕ × ℕ))
    (hu : ∀ x ∈ U, x.1 < k*P ∧ x.2 < k*P)
    {Z : Finset (ℕ × (Fin d → ℕ × ℕ))}
    (hz : ∀ p ∈ Z, ∀ i, p.2 i ∈ U)
    (hp : ∀ p ∈ Z, ∀ q ∈ Z, (fun p : ℕ × (Fin d → ℕ × ℕ) =>
    (fun i : Fin d =>
      (((p.2 i).1+k*(m^(2*i.val)*p.1))%(k*P),
        ((p.2 i).2+k*(m^(2*i.val+1)*p.1))%(k*P)))) p =
      (fun p : ℕ × (Fin d → ℕ × ℕ) =>
    (fun i : Fin d =>
      (((p.2 i).1+k*(m^(2*i.val)*p.1))%(k*P),
        ((p.2 i).2+k*(m^(2*i.val+1)*p.1))%(k*P)))) q) :
    (Z.image Prod.fst).card = Z.card := by
  apply card_image_of_injOn
  intro p a q b he
  change p.1 = q.1 at he
  refine Prod.ext he ?_
  funext i
  have h := congrFun (hp p a q b) i
  dsimp only at h
  rw [he] at h
  have h₁ := hu _ (hz p a i)
  have h₂ := hu _ (hz q b i)
  apply Prod.ext
  · apply Nat.ModEq.eq_of_lt_of_lt _ h₁.1 h₂.1
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (k*(m^(2*i.val)*q.1)))
      (congrArg Prod.fst h)
  · apply Nat.ModEq.eq_of_lt_of_lt _ h₁.2 h₂.2
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (k*(m^(2*i.val+1)*q.1)))
      (congrArg Prod.snd h)

theorem shell_index {k d P m Q w L H α β : ℕ}
    (hk : 0 < k) (hp : 0 < P) (hl : k*L ≤ P)
    (hq : 0 < Q) (hpq : P = m*Q)
    (z : Fin d → ℕ × ℕ)
    (hf : ∀ i, ((z i).1+H < P ∧ (z i).2 < P ∧ β*(z i).2+α*L < β*P+α*(z i).1) ∨
      (P ≤ (z i).1 ∧ (z i).1 < P+L ∧ P ≤ (z i).2%P+L ∧
        β*P+α*(z i).1 ≤ α*P+β*((z i).2%P)+α*L ∧ (z i).2 < k*P)) :
    k*(fun z : Fin d → ℕ × ℕ => ∑ i, ((w+1)*(z i).1^2+((z i).2%P)^2)) z/Q^2 < k*d*(4*w+5)*m^2+1 := by
  have h := sum_le_card_nsmul univ (fun i => (w+1)*(z i).1^2+((z i).2%P)^2)
    ((4*w+5)*P^2) (fun i _ => fold_cost_bounded hk hp hl (hf i))
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at h
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < Q^2)).mpr
  refine (Nat.mul_le_mul_left k h).trans_lt ?_
  rw [hpq]
  nlinarith only [show 0 < Q^2 by positivity]

end WMean

namespace WMean

set_option maxHeartbeats 1150000 in
theorem cyclic_fiber {d k P m Q L H α β w : ℕ}
    (hk : 0 < k) (hp : 0 < P) (hl : k*L ≤ P)
    (hw : (k+1)*P^2 ≤ w*H^2) (hm : 0 < m) (hq : 0 < Q)
    (hpq : P = m*Q) (he : P = m^(2*d)) (hc : Nat.Coprime P k)
    (U : Finset (ℕ × ℕ))
    (hu : ∀ x ∈ U, x.1 < k*P ∧ x.2 < k*P)
    (hf : ∀ x ∈ U, (x.1+H < P ∧ x.2 < P ∧ β*x.2+α*L < β*P+α*x.1) ∨
      (P ≤ x.1 ∧ x.1 < P+L ∧ P ≤ x.2%P+L ∧
        β*P+α*x.1 ≤ α*P+β*(x.2%P)+α*L ∧ x.2 < k*P)) (X : Finset ℕ) :
    ∃ A ⊆ X, X.card*U.card^d ≤ ((k*P)^2)^d*(k*d*(4*w+5)*m^2+1)*A.card ∧
      ∀ v : Fin k → ℕ, ∀ u ∈ A, (∀ j, v j ∈ A) →
          (∑ j, v j) ≡ k*u [MOD P] → ∀ j, v j ≡ u [MOD P] := by
  let E := (fun z : Fin d → ℕ × ℕ => ∑ i, ((w+1)*(z i).1^2+((z i).2%P)^2))
  let phase := (fun p : ℕ × (Fin d → ℕ × ℕ) =>
    (fun i : Fin d =>
      (((p.2 i).1+k*(m^(2*i.val)*p.1))%(k*P),
        ((p.2 i).2+k*(m^(2*i.val+1)*p.1))%(k*P))))
  let R := range (k*P)
  let D := Fintype.piFinset (fun _ : Fin d => R ×ˢ R)
  let T := D ×ˢ range (k*d*(4*w+5)*m^2+1)
  let S := X ×ˢ Fintype.piFinset (fun _ : Fin d => U)
  let g := fun p : ℕ × (Fin d → ℕ × ℕ) => (phase p,k*E p.2/Q^2)
  have hz (p : ℕ × (Fin d → ℕ × ℕ)) (h : p ∈ S) (i : Fin d) : p.2 i ∈ U :=
    Fintype.mem_piFinset.mp (mem_product.mp h).2 i
  have hkp := Nat.mul_pos hk hp
  have ht : T.Nonempty := by
    have hr : R.Nonempty := ⟨0,mem_range.mpr hkp⟩
    exact (Fintype.piFinset_nonempty.mpr (fun _ => hr.product hr)).product
      ⟨0,mem_range.mpr (by omega)⟩
  have hg (p : ℕ × (Fin d → ℕ × ℕ)) (h : p ∈ S) : g p ∈ T := by
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_range.mpr ?_⟩
    · intro i
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hkp),mem_range.mpr (Nat.mod_lt _ hkp)⟩
    exact shell_index hk hp hl hq hpq p.2 (fun i => hf _ (hz p h i))
  obtain ⟨a,-,ha⟩ := rich_fiber S T g hg ht
  let Z := S.filter fun p => g p = a
  have hzs (p) (h : p ∈ Z) := (mem_filter.mp h).1
  have hzg (p) (h : p ∈ Z) (q) (h' : q ∈ Z) : g p = g q :=
    (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  have heq (p) (h : p ∈ Z) (q) (h' : q ∈ Z) : phase p = phase q :=
    congrArg Prod.fst (hzg p h q h')
  refine ⟨Z.image Prod.fst,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,h,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hzs p h)).1
  · rw [project_unique U hu (fun p h => hz p (hzs p h)) heq]
    have h₁ : S.card = X.card*U.card^d := by
      simp only [S,card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    have h₂ : T.card = ((k*P)^2)^d*(k*d*(4*w+5)*m^2+1) := by
      simp only [T,D,R,card_product,card_range,Fintype.card_piFinset,prod_const,card_univ,
        Fintype.card_fin,sq]
    rw [h₁,h₂] at ha
    exact ha
  intro v u hu' hv hsum
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hu'
  choose p hp' hv' using fun j => mem_image.mp (hv j)
  have hh : (∑ j, (p j).1) ≡ k*q.1 [MOD P] := by
    have hh (j) : (p j).1 = v j := hv' j
    simp_rw [hh]
    exact hsum
  have hrec := same_shell hk hp hl hw hm hq hpq he hc (v := fun j => (p j).1)
    (u := q.1) (z := fun j => (p j).2) (y := q.2) (E := E) (fun _ => rfl)
    (fun j i => hf _ (hz _ (hzs _ (hp' j)) i))
    (fun i => hf _ (hz _ (hzs _ hq') i))
    (fun j => heq _ (hp' j) _ hq')
    (fun j => congrArg Prod.snd (hzg _ (hp' j) _ hq')) hh
  intro j
  rw [← hv' j]
  exact hrec j

end WMean

namespace WMean

theorem power_bound {d k n P m Q L H α β w b : ℕ}
    (hk : 2 ≤ k) (hn : 0 < n) (hs : k*n ≤ P^2)
    (hβ : 0 < β) (hl : k*L ≤ P) (hh : L+H ≤ P) (hw : (k+1)*P^2 ≤ w*H^2)
    (hm : 0 < m) (hq : 0 < Q) (hpq : P = m*Q)
    (he : P = m^(2*d)) (hb : P = (k+1)^b) :
    ∃ A : Finset ℕ, A ⊆ (Icc 1 n).image (fun m => m ^ k) ∧
      n*((P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/β))+k*(∑ j ∈ range L, min L (α*(L-j)/β)))^d ≤ (k+1)*(((k*P)^2)^d*(k*d*(4*w+5)*m^2+1))*A.card ∧
      ∀ x : Fin k → ℕ, ∀ y ∈ A, (∀ i, x i ∈ A) → ∑ i, x i = k*y → ∀ i, x i = y := by
  have hk' : 0 < k := by omega
  have hp : 0 < P := by rw [hpq]; positivity
  have hc : Nat.Coprime P k := by
    rw [hb]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)).symm.pow_left b
  obtain ⟨X,hX,hx⟩ := many_roots k n hn
  obtain ⟨U,hU,hu,hf⟩ := fold_block (α := α) hk hp hh hβ
  obtain ⟨A,ha,hsize,havg⟩ := cyclic_fiber hk' hp hl hw hm hq hpq he hc U hu hf
    (X.image (fun a => a^k))
  rw [card_image_of_injective _ (Nat.pow_left_injective hk'.ne'),hU] at hsize
  refine ⟨A,?_,?_,?_⟩
  · exact ha.trans (image_mono _ (show X ⊆ Icc 1 n from fun _ h => mem_Icc.mpr (hx _ h).1))
  · calc
      _ ≤ (k+1)*X.card*((P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/β))+k*(∑ j ∈ range L, min L (α*(L-j)/β)))^d := Nat.mul_le_mul_right _ hX
      _ = (k+1)*(X.card*((P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/β))+k*(∑ j ∈ range L, min L (α*(L-j)/β)))^d) := mul_assoc _ _ _
      _ ≤ _ := by rw [mul_assoc (k+1) (((k*P)^2)^d*(k*d*(4*w+5)*m^2+1))]
                  exact Nat.mul_le_mul_left (k+1) hsize
  intro x y hy hv hmean i
  have hph := havg x y hy hv (by rw [hmean])
  obtain ⟨a,ha',rfl⟩ := mem_image.mp (ha hy)
  choose v hv' heq using fun j => mem_image.mp (ha (hv j))
  have hvp (j) : (v j)^k = x j := heq j
  have he' : (∑ j, (v j)^k) = k*a^k := by simp_rw [hvp]; exact hmean
  have hh' : ∀ j, (v j)^k ≡ a^k [MOD P] := by simp_rw [hvp]; exact hph
  have ht := lift_mean hk hb hs (fun j => hx _ (hv' j)) (hx a ha') he' hh' i
  rw [← hvp i,ht]

end WMean

namespace WMean

theorem two_boxes {x d b c : ℕ} (h : x^2 ≤ b*c) :
    (x+d)^2 ≤ (b+1)*(c+d^2) := by
  have hcross : 2*x*d ≤ c+b*d^2 := by
    apply le_of_not_gt
    intro hle
    have hsq := Nat.pow_lt_pow_left hle (by decide : 2 ≠ 0)
    have hm := Nat.mul_le_mul_right (4*d^2) h
    zify at hm hsq
    nlinarith only [hsq,hm,sq_nonneg ((c:ℤ)-(b:ℤ)*d^2)]
  nlinarith only [h,hcross]

theorem select_sparse (X : Finset ℕ) (Z : ℕ → Finset ℕ)
    (hz : ∀ a, a ∈ Z a) (hs : ∀ a b, b ∈ Z a → a ∈ Z b) :
    ∃ A ⊆ X, X.card^2 ≤ A.card*(∑ v ∈ X, (Z v).card) ∧
      ∀ a ∈ A, ∀ b ∈ A, b ∈ Z a → a = b := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with h|h
    · subst X
      exact ⟨∅,by simp⟩
    obtain ⟨v,hv,hm⟩ := exists_min_image X (fun u => (Z u).card) h
    let D := X ∩ Z v
    have hD : D ⊆ X := inter_subset_left
    have hvd : v ∈ D := mem_inter.mpr ⟨hv,hz v⟩
    obtain ⟨B,hB,hc,hi⟩ := ih _ (sdiff_ssubset hD ⟨v,hvd⟩)
    have hnot (a) (ha : a ∈ B) : a ∉ Z v :=
      fun he => (mem_sdiff.mp (hB ha)).2 (mem_inter.mpr ⟨(mem_sdiff.mp (hB ha)).1,he⟩)
    refine ⟨insert v B,insert_subset hv (hB.trans sdiff_subset),?_,?_⟩
    · have hsum := sum_le_sum (s := D) (f := fun _ => D.card) (g := fun a => (Z a).card)
        (fun a ha => le_trans (card_le_card (show D ⊆ Z v from inter_subset_right)) (hm _ (hD ha)))
      rw [sum_const,smul_eq_mul,← sq] at hsum
      rw [card_insert_of_notMem (fun h => hnot _ h (hz v)),← card_sdiff_add_card_eq_card hD,
        ← sum_sdiff hD]
      exact (two_boxes (d := D.card) hc).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum _))
    intro a ha' b hb' hab
    rcases mem_insert.mp ha' with rfl|ha <;> rcases mem_insert.mp hb' with rfl|hb
    · rfl
    · exact False.elim (hnot _ hb hab)
    · exact False.elim (hnot _ ha (hs _ _ hab))
    exact hi _ ha _ hb hab

theorem graph_bound (X : Finset ℕ) (E : Finset (ℕ × ℕ)) :
    ∃ A ⊆ X, X.card^2 ≤ A.card*(X.card+2*E.card) ∧
      ∀ a ∈ A, ∀ b ∈ A, (a,b) ∈ E → a = b := by
  let F (x : ℕ) := E.filter fun p => p.1 = x
  let G (x : ℕ) := E.filter fun p => p.2 = x
  let Z (x : ℕ) := insert x ((F x).image Prod.snd ∪ (G x).image Prod.fst)
  have hz (a b : ℕ) : b ∈ Z a ↔ b = a ∨ (a,b) ∈ E ∨ (b,a) ∈ E := by
    simp only [Z,F,G,mem_insert,mem_union,mem_image,mem_filter,Prod.exists]
    simp
  have hs (a b) (h : b ∈ Z a) : a ∈ Z b := by rw [hz] at *; tauto
  obtain ⟨A,ha,hb,hc⟩ := select_sparse X Z (fun a => mem_insert_self _ _) hs
  refine ⟨A,ha,hb.trans (Nat.mul_le_mul_left _ ?_),fun a h b h' e =>
    hc _ h _ h' ((hz a b).mpr (.inr (.inl e)))⟩
  have h₁ : ∑ x ∈ X, (F x).card ≤ E.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter E X Prod.fst]
    exact card_filter_le _ _
  have h₂ : ∑ x ∈ X, (G x).card ≤ E.card := by
    unfold G
    rw [sum_card_fiberwise_eq_card_filter E X Prod.snd]
    exact card_filter_le _ _
  have h₃ (x) : (Z x).card ≤ (F x).card+(G x).card+1 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)
  have h₄ := sum_le_sum (s := X) (fun x _ => h₃ x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h₄
  omega

end WMean

namespace WMean

theorem prune {k n B C : ℕ} (hn : 0 < n) (_hb : 0 < B)
    {X D : Finset ℕ} {E F : Finset (ℕ × ℕ)}
    (hx : X ⊆ (Icc 1 n).image (fun a => a^k)) (hsize : n ≤ B*X.card)
    (hd : 2*B*D.card ≤ n) (he : E.card ≤ B*n) (hf : F.card ≤ C*n) :
    ∃ A ⊆ X \ D, n ≤ ((2*B)^2*(1+2*(B+C)))*A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, (a,b) ∈ E ∪ F → a = b := by
  obtain ⟨A,hA,h,hsep⟩ := graph_bound (X \ D) (E ∪ F)
  refine ⟨A,hA,?_,hsep⟩
  have h₁ : X.card ≤ (X \ D).card + D.card := by
    rw [card_sdiff]
    have := card_le_card (show D ∩ X ⊆ D from inter_subset_left)
    omega
  have h₂ : n ≤ 2*B*(X \ D).card := by nlinarith only [Nat.mul_le_mul_left B h₁,hd,hsize]
  have h₃ : (X \ D).card ≤ n := by
    have h₀ : (Icc 1 n).card = n := by simp
    exact (card_le_card (sdiff_subset.trans hx)).trans (card_image_le.trans h₀.le)
  have h₄ := (card_union_le E F).trans (Nat.add_le_add he hf)
  have h₅ : (X \ D).card+2*(E ∪ F).card ≤ (1+2*(B+C))*n := by
    nlinarith only [h₃,h₄]
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    n*n = n^2 := (sq _).symm
    _ ≤ (2*B*(X \ D).card)^2 := Nat.pow_le_pow_left h₂ 2
    _ = (2*B)^2*(X \ D).card^2 := mul_pow _ _ _
    _ ≤ (2*B)^2*(A.card*((1+2*(B+C))*n)) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ h₅))
    _ = _ := by ring

end WMean

namespace WMean

theorem deficit_bound (b α L : ℕ) :
    2*α*(∑ j ∈ range L, (b-α*(j+1))) + (b-α*L)^2 ≤ b^2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h : 2*α*(b-α*(L+1))+(b-α*(L+1))^2 ≤ (b-α*L)^2 := by
      by_cases he : b ≤ α*(L+1)
      · simp [Nat.sub_eq_zero_of_le he]
      have he' : b-α*L = b-α*(L+1)+α := by
        rw [mul_add,mul_one] at *
        omega
      rw [he']
      nlinarith
    rw [sum_range_succ,mul_add]
    omega

theorem upright (L α β t : ℕ) :
    (∑ j ∈ range L, min t (α*(L-j)/β)) =
      ∑ j ∈ range L, min t (α*(j+1)/β) := by
  rw [← sum_range_reflect (fun j => min t (α*(j+1)/β)) L]
  apply sum_congr rfl
  intro j hj
  rw [show L-1-j+1 = L-j by have := mem_range.mp hj; omega]

theorem copied_strip (L α : ℕ) {β : ℕ} (hb : 0 < β) :
    2*α*β*L^2 ≤
      2*α*β*(∑ j ∈ range L, min L (α*(L-j)/β)) + (β*L)^2 + 2*α*β*L := by
  rw [upright]
  have h (j : ℕ) : β*L ≤ β*min L (α*(j+1)/β) + (β*L-α*(j+1)) + β := by
    rcases le_total L (α*(j+1)/β) with h|h
    · rw [min_eq_left h]; omega
    rw [min_eq_right h]
    have h₀ := Nat.lt_mul_div_succ (α*(j+1)) hb
    rw [mul_add β,mul_one] at h₀
    omega
  have hh := sum_le_sum (s := range L) (fun j _ => h j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,← mul_sum,
    smul_eq_mul,smul_eq_mul] at hh
  have hd := (Nat.le_add_right _ _).trans (deficit_bound (β*L) α L)
  nlinarith only [hd,Nat.mul_le_mul_left (2*α) hh]

theorem removed_strip (L P α β : ℕ) :
    2*β*(∑ j ∈ range L, min P (α*(L-j)/β)) ≤ α*L*(L+1) := by
  rw [upright]
  have hh (j : ℕ) : β*min P (α*(j+1)/β) ≤ α*(j+1) :=
    (Nat.mul_le_mul_left β (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have h := sum_le_sum (s := range L) (fun j _ => hh j)
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at h
  have ht : (∑ j ∈ range L, j)*2+L*2 = L*(L+1) := by
    rw [sum_range_id_mul_two]
    cases L with
    | zero => simp
    | succ L => rw [Nat.add_sub_cancel]; ring
  nlinarith only [congrArg (α*·) ht,h]

theorem volume_gain (L P H k α : ℕ) {β : ℕ} (hb : 0 < β) :
    2*α*β*((P-H)*P+k*L^2) ≤
        2*α*β*((P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/β))+k*(∑ j ∈ range L, min L (α*(L-j)/β)))
      + (α^2+k*β^2)*L^2 + (α^2+2*k*α*β)*L := by
  have h := removed_strip L P α β
  have h₁ := copied_strip L α hb
  have h₂ : (P-H)*P ≤ (P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/β))+(∑ j ∈ range L, min P (α*(L-j)/β)) := by omega
  nlinarith only [Nat.mul_le_mul_left (2*α*β) h₂,Nat.mul_le_mul_left α h,
    Nat.mul_le_mul_left k h₁]

end WMean

namespace WMean

theorem tilt_round {k P L H V a s : ℝ} (hp : 1 ≤ P) (hl : 0 ≤ L)
    (hlp : L ≤ P) (hkl : k*L ≤ P)
    (hs : s^2 = k) (h₂ : s ≤ k)
    (ha : a ≤ P*s) (hb : P*s ≤ a+1) (hc : P ≤ a)
    (hv : 2*a*P*((P-H)*P+k*L^2) ≤
      2*a*P*V+(a^2+k*P^2)*L^2+(a^2+2*k*a*P)*L) :
    P^2+(k-s)*L^2 ≤ V+(H+3)*P := by
  have hpos : 0 < 2*a*P := by have : 1 ≤ a := hp.trans hc; positivity
  have hsq : a^2+k*P^2 ≤ 2*a*P*s+1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ (1:ℝ) by norm_num),
      congrArg (· * P^2) hs]
  have hx : (a^2+k*P^2)*L^2 ≤ 2*a*P*(s*L^2+P) := by
    have hl' := pow_le_pow_left₀ hl hlp 2
    have h' : 1 ≤ 2*a := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg L),hl',
      mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have ha' : a ≤ k*P := ha.trans (by nlinarith)
  have hy : (a^2+2*k*a*P)*L ≤ 2*a*P*(2*P) := by
    have h₀ : a*L ≤ P*P := (mul_le_mul_of_nonneg_right ha' hl).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hkl (by linarith : 0 ≤ P)])
    have hap : 0 ≤ a := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h₀ hap,
      mul_le_mul_of_nonneg_left hkl hpos.le, mul_nonneg hap (sq_nonneg P)]
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [hv,hx,hy]

theorem length_round {k P L s G : ℝ} (hk : 2 ≤ k) (hp : 0 ≤ P) (hl : 0 ≤ L)
    (hkl : k*L ≤ P) (hl' : P ≤ k*(L+1)) (hs : 0 ≤ s) (hsk : s ≤ k)
    (hg : (G-1)*k^2 = k-s) :
    G*P^2 ≤ P^2 + (k-s)*L^2 + 2*P := by
  have h₀ : P^2-(k*L)^2 ≤ k*(2*P) := by
    have ht := mul_le_mul (show P-k*L ≤ k by linarith)
      (show P+k*L ≤ 2*P by linarith) (by nlinarith) (by linarith)
    nlinarith only [ht]
  apply le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
  nlinarith only [congrArg (· * P^2) hg,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hsk),
    mul_nonneg (mul_nonneg hs (show 0 ≤ k by linarith)) hp]

theorem retain_half {P G H V : ℝ} {d : ℕ} (hd : 0 < d) (hg : 1 ≤ G)
    (hp : 24*(d:ℝ) ≤ P) (hh : 4*d*H ≤ P+4*d)
    (hv : G*P^2 ≤ V+(H+5)*P) :
    (G*P^2)^d ≤ 2*V^d := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have dp : 0 < (d : ℝ) := by positivity
  have hpp : 0 ≤ P := by linarith
  have h₁ : 2*d*((H+5)*P) ≤ G*P^2 := by
    have h : 2*d*(H+5) ≤ P := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h hpp,
      mul_le_mul_of_nonneg_right hg (sq_nonneg P)]
  let t : ℝ := -(1/(2*d))
  have h₂ : (2*d)*t = -1 := by unfold t; field_simp
  have h₃ : 0 ≤ 1+t := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)*d by positivity)
    linarith
  have h₄ : (1+t)*(G*P^2) ≤ V := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)*d by positivity)
    nlinarith only [congrArg (· * (G*P^2)) h₂,h₁,mul_le_mul_of_nonneg_left hv dp.le]
  have h₅ : 1 ≤ 2*(1+t)^d := by
    linarith only [h₂,one_add_mul_le_pow (show -2 ≤ t by linarith) d]
  have hgg : 0 ≤ G*P^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h := pow_le_pow_left₀ (mul_nonneg h₃ hgg) h₄ d
  rw [mul_pow] at h
  nlinarith only [h,mul_le_mul_of_nonneg_right h₅ (pow_nonneg hgg d)]

end WMean

namespace WMean

theorem choose_triangle {d k P : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hp : 24*d ≤ P) {G : ℝ} (hG : G = 1+((k:ℝ)-Real.sqrt k)/(k:ℝ)^2) :
    ∃ L H α : ℕ, k*L ≤ P ∧ L+H ≤ P ∧
      (k+1)*P^2 ≤ ((k+1)*(4*d)^2)*H^2 ∧
      (G*(P:ℝ)^2)^d ≤ 2*(((P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/P))+k*(∑ j ∈ range L, min L (α*(L-j)/P)) : ℕ):ℝ)^d := by
  let L := P/k
  let H := P/(4*d)+1
  let s := Real.sqrt (k:ℝ)
  let α := ⌊(P:ℝ)*s⌋₊
  let V := (P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/P))+k*(∑ j ∈ range L, min L (α*(L-j)/P))
  have h₀ : 0 < P := by omega
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hs : s^2 = k := Real.sq_sqrt (by positivity)
  have h₁ : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have h₂ : s ≤ k := by nlinarith
  have h₃ : P ≤ 4*d*H := (Nat.lt_mul_div_succ _ (by positivity : 0 < 4*d)).le
  have h₄ : 4*d*H ≤ P+4*d := by
    unfold H
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h₅ : k*L ≤ P := Nat.mul_div_le _ _
  have h₆ : L+H ≤ P := by
    have h := Nat.mul_le_mul_right L hk
    have h' := Nat.mul_le_mul_right H (show 4 ≤ 4*d by omega)
    omega
  refine ⟨L,H,α,h₅,h₆,?_,?_⟩
  · rw [mul_assoc (k+1),← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ _)
  have hg : 1 ≤ G := by
    rw [hG]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h₂) (sq_nonneg _))
  apply retain_half (H := (H:ℝ)) hd hg (by exact_mod_cast hp) (by exact_mod_cast h₄)
  have hv : 2*α*P*((P-H)*P+k*L^2) ≤
      2*α*P*V+(α^2+k*P^2)*L^2+(α^2+2*k*α*P)*L :=
    volume_gain L P H k α h₀
  have hv' : 2*(α:ℝ)*P*(((P-H:ℕ):ℝ)*P+k*(L:ℝ)^2) ≤
      2*(α:ℝ)*P*V+((α:ℝ)^2+k*(P:ℝ)^2)*L^2+((α:ℝ)^2+2*k*α*P)*L := by
    exact_mod_cast hv
  rw [Nat.cast_sub ((Nat.le_add_left H L).trans h₆)] at hv'
  have hkl : (k:ℝ)*L ≤ P := by exact_mod_cast h₅
  have hkl' : (P:ℝ) ≤ k*((L:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ P (by omega : 0 < k)).le
  have hP : (1:ℝ) ≤ P := by exact_mod_cast h₀
  have hα : (P:ℝ) ≤ α := by
    have h : P ≤ α := Nat.le_floor (by nlinarith : (P:ℝ) ≤ (P:ℝ)*s)
    exact_mod_cast h
  have hL : (L:ℝ) ≤ P := by exact_mod_cast (Nat.le_add_right L H).trans h₆
  have hx := tilt_round hP (Nat.cast_nonneg L) hL hkl hs h₂
    (Nat.floor_le (show (0:ℝ) ≤ (P:ℝ)*s by nlinarith)) (Nat.lt_floor_add_one _).le hα hv'
  have hy := length_round hk' (Nat.cast_nonneg P) (Nat.cast_nonneg L) hkl hkl'
    (by linarith : 0 ≤ s) h₂ (G := G) (by rw [hG]; unfold s; field_simp; ring)
  change G*(P:ℝ)^2 ≤ (V:ℝ)+((H:ℝ)+5)*P
  linarith only [hx,hy]

end WMean

namespace WMean

theorem shell_factor {k d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    k*d*(4*((k+1)*(4*d)^2)+5)*m^2+1 ≤ (k*(64*(k+1)+5)+1)*d^3*m^2 := by
  have h₁ : 1 ≤ d^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₂ : 1 ≤ d^3*m^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith only [Nat.mul_le_mul_left (5*k*d*m^2) h₁,h₂]

theorem divide_volume {n P k S T A V G : ℝ} {d : ℕ}
    (hn : 0 ≤ n) (hp : 0 < P) (hk : 0 ≤ k) (ha : 0 ≤ A) (hg : 0 < G)
    (hvol : (G*P^2)^d ≤ 2*V^d) (hs : S ≤ T)
    (h : n*V^d ≤ (k+1)*(((k*P)^2)^d*S)*A) :
    n ≤ 2*(k+1)*(k^2/G)^d*T*A := by
  apply le_of_mul_le_mul_right _ (show 0 < (G*P^2)^d by positivity)
  calc
    _ ≤ n*(2*V^d) := mul_le_mul_of_nonneg_left hvol hn
    _ ≤ 2*((k+1)*(((k*P)^2)^d*S)*A) := by linarith only [h]
    _ ≤ 2*((k+1)*(((k*P)^2)^d*T)*A) := by gcongr
    _ = _ := by
      rw [div_pow,mul_pow G,mul_pow k,mul_pow (k^2)]
      field_simp

theorem real_bound {d k P : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hp : 24*d ≤ P) {G : ℝ} (hG : G = 1+((k:ℝ)-Real.sqrt k)/(k:ℝ)^2)
    {m Q n b : ℕ} (hn : 0 < n) (hs : k*n ≤ P^2)
    (hm : 0 < m) (hq : 0 < Q) (hpq : P = m*Q)
    (he : P = m^(2*d)) (hb : P = (k+1)^b) (hg : 0 < G) :
    ∃ A : Finset ℕ, A ⊆ (Icc 1 n).image (fun m => m ^ k) ∧
      (n:ℝ) ≤ 2*((k:ℝ)+1)*((k:ℝ)^2/G)^d*(((k:ℝ)*(64*(k+1)+5)+1)*d^3*m^2)*A.card ∧
      ∀ x : Fin k → ℕ, ∀ y ∈ A, (∀ i, x i ∈ A) → ∑ i, x i = k*y → ∀ i, x i = y := by
  have h₀ : 0 < P := by omega
  obtain ⟨L,H,α,hl,hh,hw,hvol⟩ := choose_triangle hk hd hp hG
  let V := (P-H)*P-(∑ j ∈ range L, min P (α*(L-j)/P))+k*(∑ j ∈ range L, min L (α*(L-j)/P))
  obtain ⟨A,ha,h,hr⟩ := power_bound (α := α) hk hn hs h₀ hl hh hw hm hq hpq he hb
  refine ⟨A,ha,?_,hr⟩
  apply divide_volume (S := ((k*d*(4*((k+1)*(4*d)^2)+5)*m^2+1:ℕ):ℝ))
    (V := (V:ℝ)) (Nat.cast_nonneg _) (by positivity : (0:ℝ) < P)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg hvol
  · exact_mod_cast (shell_factor (k := k) hd hm)
  · change n*V^d ≤ _ at h
    exact_mod_cast h

end WMean

namespace WMean

theorem balance {N E K T : ℝ} (hn : 1 < N) (he : 1 < E) (hk : 1 < K)
    (ht : T = Real.sqrt (2*Real.log E*Real.log N)) :
    ∃ d e : ℕ, 0 < d ∧ 3 ≤ e ∧ N ≤ ((K^e)^(2*d))^2 ∧
      (d:ℝ) ≤ 1+T/(2*Real.log E) ∧ E^d*(K^e)^2 ≤ E*K^6*Real.exp T := by
  have hN := Real.log_pos hn
  have hE := Real.log_pos he
  have hK := Real.log_pos hk
  have ht₀ : 0 < T := by rw [ht]; positivity
  have ht₂ : T^2 = 2*Real.log E*Real.log N := by rw [ht]; exact Real.sq_sqrt (by positivity)
  let d := ⌈T/(2*Real.log E)⌉₊
  let e := ⌈T/(4*Real.log K)⌉₊+2
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have h₀ : 0 < ⌈T/(4*Real.log K)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hl : T ≤ d*(2*Real.log E) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hl' : T ≤ (e:ℝ)*(4*Real.log K) := by
    have h := (div_le_iff₀ (by positivity : 0 < 4*Real.log K)).mp (Nat.le_ceil (T/(4*Real.log K)))
    unfold e
    push_cast
    linarith
  have hu : (d:ℝ) ≤ 1+T/(2*Real.log E) := by
    rw [add_comm]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨d,e,hd,by unfold e; omega,?_,hu,?_⟩
  · have hp : 0 < K := by linarith
    apply (Real.log_le_log_iff (by linarith : 0 < N) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    have h₁ : Real.log N ≤ d*T := by
      apply le_of_mul_le_mul_left _ hE
      nlinarith only [ht₂,mul_le_mul_of_nonneg_right hl ht₀.le]
    nlinarith only [h₁,mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg d)]
  · have hk' : 0 < K := by linarith
    have he' : 0 < E := by linarith
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp]
    push_cast
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2*Real.log E)).mp
      (show (d:ℝ)-1 ≤ T/(2*Real.log E) by linarith)
    have h₂ := (le_div_iff₀ (by positivity : 0 < 4*Real.log K)).mp
      (show (e:ℝ)-3 ≤ T/(4*Real.log K) by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ T/(4*Real.log K))
        unfold e
        push_cast
        linarith)
    linarith

end WMean

namespace WMean

theorem growth {d e k : ℕ} (hd : 0 < d) (he : 3 ≤ e) (hk : 2 ≤ k) :
    24*d ≤ ((k+1)^e)^(2*d) := by
  have h : 27 ≤ (k+1)^e := by
    calc
      27 = (3:ℕ)^3 := by norm_num
      _ ≤ (k+1)^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) he
  have h₁ := Nat.le_self_pow hd.ne' ((k+1)^e)
  have h₂ : d < ((k+1)^e)^d := Nat.lt_pow_self (by omega)
  rw [mul_comm 2,pow_mul,sq]
  exact Nat.mul_le_mul (by omega) h₂.le

set_option maxHeartbeats 1200000 in
theorem explicit_rate {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    let G := 1+((k:ℝ)-Real.sqrt k)/(k:ℝ)^2
    let E := (k:ℝ)^2/G
    let T := Real.sqrt (2*Real.log E*Real.log ((k:ℝ)*n))
    1 < E ∧ Real.log E < 2*Real.log k ∧
    ∃ A : Finset ℕ, A ⊆ (Icc 1 n).image (fun m => m ^ k) ∧
      (n:ℝ) ≤ 2*((k:ℝ)+1)^7*((k:ℝ)*(64*(k+1)+5)+1)*E*
        (1+T/(2*Real.log E))^3*Real.exp T*A.card ∧
      ∀ x : Fin k → ℕ, ∀ y ∈ A, (∀ i, x i ∈ A) → ∑ i, x i = k*y → ∀ i, x i = y := by
  intro G E T
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hkp : (0:ℝ) < k := by linarith
  have hG : 1 < G := by
    have hl : Real.sqrt k < (k:ℝ) := (Real.sqrt_lt hkp.le hkp.le).mpr (by nlinarith)
    unfold G
    exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hl) (by positivity))
  have hg : 0 < G := by linarith
  have hG' : G ≤ 2 := by
    have ht : ((k:ℝ)-Real.sqrt k)/(k:ℝ)^2 ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.sqrt_nonneg (k:ℝ)])
    unfold G
    linarith
  have hE : 1 < E := (lt_div_iff₀ hg).mpr (by nlinarith)
  have hep : 0 < E := by linarith
  refine ⟨hE,?_,?_⟩
  · have hE' : E < (k:ℝ)^2 := (div_lt_iff₀ hg).mpr (by nlinarith [mul_lt_mul_of_pos_left hG (sq_pos_of_pos hkp)])
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_lt_log hep hE'
  obtain ⟨d,e,hd,he,hs,hdu,hprod⟩ := balance (N := (k:ℝ)*n) (K := (k:ℝ)+1)
    (T := T) (by nlinarith) hE (by linarith) rfl
  let m := (k+1)^e
  let P := m^(2*d)
  have hs' : k*n ≤ P^2 := by
    unfold P m
    exact_mod_cast hs
  have hp : P = m*m^(2*d-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*d)]
  have hb : P = (k+1)^(e*(2*d)) := by rw [pow_mul]
  obtain ⟨A,ha,h,hr⟩ := real_bound hk hd (growth hd he hk) (G := G) rfl hn hs'
    (by unfold m; positivity) (by unfold m; positivity) hp rfl hb hg
  refine ⟨A,ha,h.trans ?_,hr⟩
  have hq : E^d*(m:ℝ)^2 ≤ E*((k:ℝ)+1)^6*Real.exp T := by
    unfold m
    push_cast
    exact hprod
  calc
    _ = 2*((k:ℝ)+1)*((k:ℝ)*(64*(k+1)+5)+1)*d^3*
        (E^d*(m:ℝ)^2)*A.card := by unfold E; ring
    _ ≤ 2*((k:ℝ)+1)*((k:ℝ)*(64*(k+1)+5)+1)*
        (1+T/(2*Real.log E))^3*(E*((k:ℝ)+1)^6*Real.exp T)*A.card := by
      have := Real.log_pos hE
      have : 0 ≤ T := Real.sqrt_nonneg _
      gcongr
    _ = _ := by ring

end WMean

/- A pair hits a tuple if both endpoints occur among the displayed
   powers, the centre included. Pairs need not be disjoint and may
   hit arbitrarily many tuples. These are two separate open estimates. -/

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n →
    ∃ (X : Finset ℕ) (E : Finset (ℕ × ℕ)),
      X ⊆ (Icc 1 n).image (fun a => a^k) ∧ n ≤ B*X.card ∧ E.card ≤ B*n ∧
      ∀ x : Fin k → ℕ, ∀ y ∈ X, (∀ i, x i ∈ X) → ∑ i, x i = k*y →
        (Function.Injective x ∧ ∀ i, x i ≠ y) →
        ∃ a ∈ insert y (univ.image x), ∃ b ∈ insert y (univ.image x), a ≠ b ∧ (a,b) ∈ E

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ r : ℕ, 0 < r → ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ∃ (D : Finset ℕ) (F : Finset (ℕ × ℕ)), r*D.card ≤ n ∧ F.card ≤ C*n ∧
      let U := (Icc 1 n).image (fun a => a^k) \ D
      ∀ x : Fin k → ℕ, ∀ y ∈ U, (∀ i, x i ∈ U) → ∑ i, x i = k*y →
        ¬ (Function.Injective x ∧ ∀ i, x i ≠ y) → (∃ i, x i ≠ y) →
        ∃ a ∈ insert y (univ.image x), ∃ b ∈ insert y (univ.image x), a ≠ b ∧ (a,b) ∈ F

theorem main : H1 → H2 → type_of% @OMA.S_positive_density_mean_free_powers.main := by
  intro h₁ h₂ k hk
  obtain ⟨B,hB,hdist⟩ := h₁ k hk
  obtain ⟨C,hrep⟩ := h₂ k hk (2*B) (by positivity)
  let L := (2*B)^2*(1+2*(B+C))
  have hl : 0 < (L:ℝ) := by unfold L; positivity
  refine ⟨(L:ℝ)⁻¹,by positivity,?_⟩
  intro n hn
  obtain ⟨X,E,hX,hb,he,hcover⟩ := hdist n hn
  obtain ⟨D,F,hd,hf,hhit⟩ := hrep n hn
  obtain ⟨A,hA,ha,hsep⟩ := WMean.prune hn hB hX hb hd he hf
  have hax : A ⊆ X := hA.trans sdiff_subset
  have hau : A ⊆ (Icc 1 n).image (fun a => a^k) \ D :=
    hA.trans (sdiff_subset_sdiff hX (Subset.refl _))
  refine ⟨A,hax.trans hX,?_,?_⟩
  · apply (inv_mul_le_iff₀ hl).mpr
    exact_mod_cast (show n ≤ L*A.card from ha)
  intro x y hy hx hmean i
  by_contra hne
  have hs : insert y (univ.image x) ⊆ A := by
    apply insert_subset hy
    intro a h
    obtain ⟨j,-,rfl⟩ := mem_image.mp h
    exact hx j
  by_cases h : Function.Injective x ∧ ∀ j, x j ≠ y
  · obtain ⟨a,ha',b,hb',hne',hmem⟩ := hcover x y (hax hy) (fun j => hax (hx j)) hmean h
    exact hne' (hsep a (hs ha') b (hs hb') (mem_union_left _ hmem))
  · obtain ⟨a,ha',b,hb',hne',hmem⟩ := hhit x y (hau hy) (fun j => hau (hx j)) hmean h ⟨i,hne⟩
    exact hne' (hsep a (hs ha') b (hs hb') (mem_union_right _ hmem))

end OMA.R_positive_density_mean_free_powers_R1
