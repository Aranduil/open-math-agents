import OMAReductions.R_Erdos28_erdos_28_R2

/-!
# Popular differences far out in a dense additive basis

Credit: @winsid96
Source: https://www.erdosproblems.com/28
Dense branch of PR #22603 by @sanchan.

Fix a multiplicity k and an integer L ≥ 1. Under the density and cap
assumptions put J = 12ML · 64^(k+1) and C = 6M²J. For every sufficiently
large H at least H/C distinct gaps 0 < d < H occur k or more times
between elements of B in (LH, JH]. Neither coverage nor aperiodicity
is needed for this estimate once the prefix bounds are known.

The proof keeps a squared population term when passing between scales.
This allows fluctuations in the number of points in each interval.
A pair of occurrences of one gap gives two representations of one sum,
so the sum cap controls the second moment of the gap counts.

The two open questions separate gaps with infinitely many occurrences
from gaps with only finitely many. To rule out this branch, it would
suffice to prove that the former have density zero and that some k and L
make the latter sparse in every fixed window along a subsequence.
-/

namespace OMA.R_Erdos28_erdos_28_R2_H2_R2

open Filter AdditiveCombinatorics Finset
open scoped Classical

section

lemma cauchy (s : Finset ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) s (fun _ => 1) f

lemma bucket (S : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ x ∈ S, f x < q) :
    S.card^2 ≤ q * ((S ×ˢ S).filter fun p => f p.1 = f p.2).card := by
  let V := fun i => S.filter (fun x => f x = i)
  have split : S.card = ∑ i ∈ range q, (V i).card :=
    card_eq_sum_card_fiberwise (f := f) fun x hx => mem_range.mpr (hf x hx)
  let P := (S ×ˢ S).filter fun p => f p.1 = f p.2
  have pairs : P.card = ∑ i ∈ range q, (V i).card ^ 2 := by
    have mp : Set.MapsTo (fun p : ℕ × ℕ => f p.1) (P : Set _) (range q) :=
      fun p hp => mem_range.mpr (hf p.1 (mem_product.mp (mem_filter.mp hp).1).1)
    rw [card_eq_sum_card_fiberwise mp]
    apply sum_congr rfl
    intro i _
    have e : (P.filter fun p => f p.1 = i) = V i ×ˢ V i := by
      ext p
      simp only [P,V,mem_filter,mem_product]
      grind
    rw [e,card_product,sq]
  change S.card ^ 2 ≤ q * P.card
  rw [split, pairs]
  simpa only [card_range] using cauchy (range q) (fun i => (V i).card)

/-- Compress a pair in a common bucket into a nonnegative gap and its lower endpoint. -/
lemma nearby (S : Finset ℕ) (H J : ℕ) (hH : 0 < H)
    (sub : ∀ x ∈ S, x ≤ J*H) :
    S.card^2 ≤ (J+1) * (2 * ∑ d ∈ range H, (S.filter fun x => x+d ∈ S).card) := by
  let P := (S ×ˢ S).filter fun p => p.1/H = p.2/H
  have low := bucket S (fun x => x/H) (J+1) (fun x hx =>
    (Nat.div_lt_iff_lt_mul hH).mpr (by rw [Nat.add_mul,one_mul];have := sub x hx;omega))
  let F := fun d => S.filter (fun x => x+d ∈ S)
  let V := (range H).sigma F
  let f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨p.2-p.1,p.1⟩
  have hi : ((P.filter fun p => p.1 ≤ p.2)).card ≤ V.card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨m,ord⟩ := mem_filter.mp hp
      obtain ⟨m,eq⟩ := mem_filter.mp m
      obtain ⟨x,y⟩ := mem_product.mp m
      have a := (Nat.div_lt_iff_lt_mul hH).mp
        (show p.2/H < p.1/H+1 by omega)
      rw [Nat.add_mul,one_mul,Nat.mul_comm _ H] at a
      have := Nat.mul_div_le p.1 H
      exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp [f];omega),
        mem_filter.mpr ⟨x,by dsimp [f];rw [Nat.add_sub_of_le ord];exact y⟩⟩
    · rintro ⟨a,b⟩ h ⟨x,y⟩ g he
      have u : a ≤ b := (mem_filter.mp h).2
      have v : x ≤ y := (mem_filter.mp g).2
      have he₁ : b-a=y-x := congrArg Sigma.fst he
      have he₂ : a=x := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
      simp only [Prod.mk.injEq]
      omega
  have rev : (P.filter fun p => ¬p.1 ≤ p.2).card ≤ (P.filter fun p => p.1 ≤ p.2).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨a,b⟩ h
      simp only [P,mem_coe,mem_filter,mem_product,Prod.fst_swap,Prod.snd_swap] at h ⊢
      exact ⟨⟨⟨h.1.1.2,h.1.1.1⟩,h.1.2.symm⟩,(lt_of_not_ge h.2).le⟩
    · exact Prod.swap_injective.injOn
  have cv : V.card = ∑ d ∈ range H, (F d).card := by simp [V]
  refine low.trans (Nat.mul_le_mul_left _ ?_)
  change P.card ≤ 2 * ∑ d ∈ range H, (F d).card
  have parts := card_filter_add_card_filter_not (s := P) (fun p => p.1 ≤ p.2)
  omega

end

section

/-- Compare gap energy directly to the cap on sums. Map two occurrences
of d to (x,y+d) and to a representation (x+d,y) of the same sum. -/
lemma gap_energy {B : Set ℕ} {M : ℕ} (cap : ∀ n, sumRep B n ≤ M)
    (S : Finset ℕ) (hs : ∀ x ∈ S, x ∈ B) (H : ℕ) :
    ∑ d ∈ range H, (S.filter fun x => x+d ∈ S).card^2 ≤ M*S.card^2 := by
  let F := fun d => S.filter (fun x => x+d ∈ S)
  let V := (range H).sigma fun d => F d ×ˢ F d
  let R := fun p : ℕ × ℕ =>
    (Finset.HasAntidiagonal.antidiagonal (p.1+p.2)).filter (fun q => q.1 ∈ B ∧ q.2 ∈ B)
  let W := (S ×ˢ S).sigma R
  have cv : V.card = ∑ d ∈ range H, (F d).card^2 := by simp [V,sq]
  have cw : W.card ≤ M*S.card^2 := by
    calc
      W.card = ∑ p ∈ S ×ˢ S, (R p).card := by simp [W]
      _ ≤ ∑ _p ∈ S ×ˢ S, M := sum_le_sum fun p _ => by
        simpa only [sumRep_def] using cap (p.1+p.2)
      _ = _ := by simp [sq,mul_comm]
  let f : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    fun t => ⟨(t.2.1,t.2.2+t.1),(t.2.1+t.1,t.2.2)⟩
  have inj : V.card ≤ W.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨d,x,y⟩ hv
      obtain ⟨_,h⟩ := mem_sigma.mp hv
      obtain ⟨hx,hy⟩ := mem_product.mp h
      obtain ⟨x1,x2⟩ := mem_filter.mp hx
      obtain ⟨y1,y2⟩ := mem_filter.mp hy
      apply mem_sigma.mpr
      exact ⟨mem_product.mpr ⟨x1,y2⟩,mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (show x+d+y=x+(y+d) by omega),hs _ x2,hs _ y1⟩⟩
    · rintro ⟨d,x,y⟩ _ ⟨e,z,w⟩ _ h
      have h1 : (x,y+d)=(z,w+e) := congrArg Sigma.fst h
      have h2 : (x+d,y)=(z+e,w) := congrArg (fun p : Σ _ : ℕ × ℕ, ℕ × ℕ => p.2) h
      obtain ⟨rfl,_⟩ := Prod.mk.inj h1
      obtain ⟨hde,rfl⟩ := Prod.mk.inj h2
      rw [Nat.add_left_cancel hde]
  rw [cv] at inj
  exact inj.trans cw

/-- A quadratic bound turns a large first moment into a lower bound
for the number of distinct popular gaps. Include zero for now. -/
lemma many {H k C : ℕ} (f : ℕ → ℕ) (hH : 0 < H)
    (lo : (k+1)*H ≤ ∑ d ∈ range H, f d)
    (hi : ∑ d ∈ range H, (f d)^2 ≤ C*H) :
    H ≤ C * ((range H).filter fun d => k ≤ f d).card := by
  let P := (range H).filter fun d => k ≤ f d
  have rest : (∑ d ∈ (range H).filter (fun d => ¬k ≤ f d), f d) ≤ H*k := by
    calc
      _ ≤ ∑ _d ∈ range H, k := by
        rw [← sum_filter_add_sum_filter_not (range H) (fun d => k ≤ f d) (fun _ => k)]
        refine le_trans ?_ (Nat.le_add_left _ _)
        exact sum_le_sum fun d hd => (lt_of_not_ge (mem_filter.mp hd).2).le
      _ = _ := by simp
  have total : H ≤ ∑ d ∈ P, f d := by
    have split := sum_filter_add_sum_filter_not (range H) (fun d => k ≤ f d) f
    unfold P
    rw [add_mul,one_mul,mul_comm k] at lo
    omega
  have pay : (∑ d ∈ P, (f d)^2) ≤ C*H :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans hi
  apply Nat.le_of_mul_le_mul_right _ hH
  calc
    H*H ≤ (∑ d ∈ P, f d)^2 := by rw [← sq];exact Nat.pow_le_pow_left total _
    _ ≤ P.card * ∑ d ∈ P, (f d)^2 := cauchy P f
    _ ≤ P.card * (C*H) := Nat.mul_le_mul_left _ pay
    _ = C * P.card * H := by ring

end

section

lemma join_gaps (H : ℕ) (S T : Finset ℕ) (h : Disjoint S T) :
    (∑ d ∈ range H, (S.filter fun x => x+d ∈ S).card) +
    (∑ d ∈ range H, (T.filter fun x => x+d ∈ T).card) ≤
    ∑ d ∈ range H, ((S ∪ T).filter fun x => x+d ∈ S ∪ T).card := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d _
  rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h)]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with a|b
  · obtain ⟨u,v⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_union_left _ u,mem_union_left _ v⟩
  · obtain ⟨u,v⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨mem_union_right _ u,mem_union_right _ v⟩

lemma extend_interval {B : Set ℕ} {l m r : ℕ} (lm : l ≤ m) (mr : m ≤ r) :
    let U := fun a b : ℕ => (Ioc a b).filter (· ∈ B)
    U l r = U l m ∪ U m r ∧ Disjoint (U l m) (U m r) := by
  intro U
  constructor
  · ext x
    simp only [U,mem_filter,mem_union,mem_Ioc]
    grind
  · rw [disjoint_left]
    intro x hx hy
    exact (mem_Ioc.mp (mem_filter.mp hy).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hx).1).2

lemma tail_mass {B : Set ℕ} {l r M : ℕ} (hl : 1 ≤ l)
    (h : 48*M*l ≤ r)
    (hi : ((Iic l).filter (· ∈ B)).card^2 ≤ M*(2*l+1))
    (lo : 4*r ≤ ((Iic r).filter (· ∈ B)).card^2) :
    3*r ≤ ((Ioc l r).filter (· ∈ B)).card^2 := by
  let S := (Iic l).filter (· ∈ B)
  let T := (Ioc l r).filter (· ∈ B)
  have eq : (Iic r).filter (· ∈ B) ⊆ S ∪ T := by
    intro x hx
    obtain ⟨m,b⟩ := mem_filter.mp hx
    rcases le_or_gt x l with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Iic.mpr a,b⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨a,mem_Iic.mp m⟩,b⟩)
  have mass : 4*r ≤ (S.card+T.card)^2 :=
    lo.trans (Nat.pow_le_pow_left ((card_le_card eq).trans (card_union_le _ _)) _)
  have sm : 16*S.card^2 ≤ r := by
    change S.card^2 ≤ _ at hi
    nlinarith [Nat.mul_le_mul_left M hl]
  change 3*r ≤ T.card^2
  nlinarith only [mass,sm,two_mul_le_add_sq (7*S.card) T.card,Nat.zero_le r]

/-- Telescoping step. Keep the square of the previous population,
so an unusually full inner interval can pay for a thin outer one. -/
lemma scale_step {J H t a b u v : ℕ} (j : 2 ≤ J)
    (prev : 3*t*(J*H) + a^2 ≤ 9*J*u)
    (mass : 3*(4*J*H) ≤ (a+b)^2)
    (pairs : b^2 ≤ (4*J+1)*(2*v)) :
    3*(t+1)*(4*J*H) + (a+b)^2 ≤ 9*(4*J)*(u+v) := by
  have budget : b^2 ≤ 9*J*v := by
    nlinarith [Nat.mul_le_mul_right v (show 2 ≤ J from by omega)]
  nlinarith only [prev,mass,budget,two_mul_le_add_sq a b]

end

section

/-- At depth t the tail spans t geometric scales past 12MLH.
The first moment of the gap counts grows at least linearly in t. -/
theorem accumulate {B : Set ℕ} {M L H : ℕ} (hM : 6 ≤ M) (hL : 1 ≤ L)
    (hH : 0 < H)
    (hi : ∀ N, ((Iic N).filter (· ∈ B)).card^2 ≤ M*(2*N+1))
    (lo : ∀ N ≥ H, 4*N ≤ ((Iic N).filter (· ∈ B)).card^2) (t : ℕ) :
    let J := 12*M*L*4^t
    let S := (Ioc (L*H) (J*H)).filter (· ∈ B)
    3*t*(J*H) + S.card^2 ≤ 9*J*∑ d ∈ range H, (S.filter fun x => x+d ∈ S).card := by
  have j0 : L ≤ 12*M*L := Nat.le_mul_of_pos_left _ (by omega)
  have j2 : 2 ≤ 12*M*L := by nlinarith
  induction t with
  | zero =>
    simp only [pow_zero,mul_one,mul_zero,zero_mul,zero_add]
    exact (nearby _ H (12*M*L) hH
      (fun x hx => (mem_Ioc.mp (mem_filter.mp hx).1).2)).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega))
  | succ t ih =>
    let J := 12*M*L*4^t
    let U := fun a b : ℕ => (Ioc a b).filter (· ∈ B)
    let S := U (L*H) (J*H)
    let T := U (J*H) (4*J*H)
    let P := fun V : Finset ℕ => ∑ d ∈ range H, (V.filter fun x => x+d ∈ V).card
    have ge : 12*M*L ≤ J := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have a : L*H ≤ J*H := Nat.mul_le_mul_right H (j0.trans ge)
    have b : J*H ≤ 4*J*H := Nat.mul_le_mul_right H (by omega)
    have hgt : 48*M*(L*H) ≤ 4*J*H := by
      nlinarith only [Nat.mul_le_mul_right H ge]
    have lpos : 1 ≤ L*H := Nat.mul_pos hL hH
    have ml : H ≤ L*H := Nat.le_mul_of_pos_left H hL
    have htail := tail_mass lpos hgt (hi _) (lo _ (ml.trans (a.trans b)))
    obtain ⟨e,dis⟩ := extend_interval (B := B) a b
    change U (L*H) (4*J*H) = S ∪ T at e
    change Disjoint S T at dis
    change 3*(4*J*H) ≤ (U (L*H) (4*J*H)).card^2 at htail
    rw [e,card_union_of_disjoint dis] at htail
    have hp : T.card^2 ≤ (4*J+1)*(2*P T) :=
      nearby T H (4*J) hH (fun x hx => (mem_Ioc.mp (mem_filter.mp hx).1).2)
    have step : 3*(t+1)*(4*J*H) + (S.card+T.card)^2 ≤ 9*(4*J)*(P S+P T) :=
      scale_step (J := J) (by omega) ih htail hp
    dsimp only
    rw [show 12*M*L*4^(t+1) = 4*J by unfold J;ring]
    change 3*(t+1)*(4*J*H) + (U (L*H) (4*J*H)).card^2 ≤
      9*(4*J)*P (U (L*H) (4*J*H))
    rw [e,card_union_of_disjoint dis]
    exact step.trans (Nat.mul_le_mul_left _ (join_gaps H S T dis))

end

section

lemma remove_zero {f : ℕ → ℕ} {k H C : ℕ}
    (size : 2*C ≤ H)
    (h : H ≤ C * ((range H).filter fun d => k ≤ f d).card) :
    H ≤ 2*C * ((range H).filter fun d => 0 < d ∧ k ≤ f d).card := by
  let P := (range H).filter fun d => 0 < d ∧ k ≤ f d
  have s : ((range H).filter fun d => k ≤ f d) ⊆ insert 0 P := by
    intro d hd
    obtain ⟨a,b⟩ := mem_filter.mp hd
    rcases Nat.eq_zero_or_pos d with e|e
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨a,e,b⟩)
  have bound := h.trans (Nat.mul_le_mul_left C
    ((card_le_card s).trans (card_insert_le 0 P)))
  change H ≤ 2*C * P.card
  nlinarith only [bound,size]

/-- For any desired multiplicity k, even after discarding all terms
up to LH, a positive fraction of gaps below H occur k or more times
in a bounded window. All constants and cutoffs are explicit. -/
theorem popular_gaps {B : Set ℕ} {M L H : ℕ} (k : ℕ) (hM : 6 ≤ M) (hL : 1 ≤ L)
    (hH : 0 < H) (cap : ∀ n, sumRep B n ≤ M)
    (hi : ∀ N, ((Iic N).filter (· ∈ B)).card^2 ≤ M*(2*N+1))
    (lo : ∀ N ≥ H, 4*N ≤ ((Iic N).filter (· ∈ B)).card^2) :
    let J := 12*M*L*4^(3*(k+1))
    let S := (Ioc (L*H) (J*H)).filter (· ∈ B)
    let C := 6*M^2*J
    C ≤ H → H ≤ C * ((range H).filter (fun d =>
      0 < d ∧ k ≤ (S.filter fun x => x+d ∈ S).card)).card := by
  intro J S C size
  have jp : 0 < J := Nat.mul_pos (Nat.mul_pos (by omega) hL) (Nat.pow_pos (by decide))
  let f := fun d => (S.filter fun x => x+d ∈ S).card
  have low : (k+1)*H ≤ ∑ d ∈ range H, f d := by
    have z : 3*(3*(k+1))*(J*H)+S.card^2 ≤ 9*J * ∑ d ∈ range H, f d :=
      accumulate hM hL hH hi lo _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 9*J by omega)
    nlinarith only [z,Nat.zero_le (S.card^2)]
  have high : ∑ d ∈ range H, (f d)^2 ≤ 3*M^2*J*H := by
    have sub : S ⊆ (Iic (J*H)).filter (· ∈ B) := by
      intro x hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Iic.mpr (mem_Ioc.mp u).2,v⟩
    have up := (Nat.pow_le_pow_left (card_le_card sub) 2).trans (hi _)
    have e : S.card^2 ≤ 3*M*(J*H) := by
      have one : 1 ≤ J*H := Nat.mul_pos jp hH
      nlinarith only [up,Nat.mul_le_mul_left M one]
    exact (gap_energy cap S (fun _ hx => (mem_filter.mp hx).2) H).trans
      ((Nat.mul_le_mul_left M e).trans (le_of_eq (by ring)))
  change H ≤ C * ((range H).filter (fun d => 0 < d ∧ k ≤ f d)).card
  have c : C = 2*(3*M^2*J) := by unfold C;ring
  rw [c] at size ⊢
  exact remove_zero size (many f hH low high)

end

/-- Do the positive gaps occurring infinitely often have density zero? -/
def H1 : Prop :=
  ∀ (B : Set ℕ) (M : ℕ), 6 ≤ M → (0 : ℕ) ∈ B →
    (∀ n, 1 ≤ sumRep B n ∧ sumRep B n ≤ M) →
    (∀ᶠ N : ℕ in atTop, 4*N ≤ ((Iic N).filter (· ∈ B)).card^2) →
    ∀ R : ℕ, ∀ᶠ H : ℕ in atTop,
      R * ((range H).filter (fun d => 0 < d ∧
        Set.Infinite {x : ℕ | x ∈ B ∧ x+d ∈ B})).card < H

/-- Can one choose a multiplicity and starting scale so that, for
every fixed end scale, the finitely occurring gaps attaining this
multiplicity in the window have lower density zero? -/
def H2 : Prop :=
  ∀ (B : Set ℕ) (M : ℕ), 6 ≤ M → (0 : ℕ) ∈ B →
    (∀ n, 1 ≤ sumRep B n ∧ sumRep B n ≤ M) →
    (∀ᶠ N : ℕ in atTop, 4*N ≤ ((Iic N).filter (· ∈ B)).card^2) →
    ∃ k L : ℕ, 1 ≤ k ∧ 1 ≤ L ∧ ∀ J R K : ℕ, ∃ H ≥ K,
      let S := (Ioc (L*H) (J*H)).filter (· ∈ B)
      R * ((range H).filter (fun d => 0 < d ∧
        Set.Finite {x : ℕ | x ∈ B ∧ x+d ∈ B} ∧
        k ≤ (S.filter fun x => x+d ∈ S).card)).card < H

lemma split_gaps (B : Set ℕ) (S : Finset ℕ) (k H : ℕ) :
    ((range H).filter (fun d => 0 < d ∧ k ≤ (S.filter fun x => x+d ∈ S).card)).card ≤
    ((range H).filter (fun d => 0 < d ∧
      Set.Infinite {x : ℕ | x ∈ B ∧ x+d ∈ B})).card +
    ((range H).filter (fun d => 0 < d ∧
      Set.Finite {x : ℕ | x ∈ B ∧ x+d ∈ B} ∧
      k ≤ (S.filter fun x => x+d ∈ S).card)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro d hd
  obtain ⟨r,pos,num⟩ := mem_filter.mp hd
  by_cases e : Set.Finite {x : ℕ | x ∈ B ∧ x+d ∈ B}
  · exact mem_union_right _ (mem_filter.mpr ⟨r,pos,e,num⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨r,pos,e⟩)

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R2.H2 := by
  intro h₁ h₂ B M hM hz hrep _ hsand _ _ dense
  obtain ⟨k,L,_,hL,hfin⟩ := h₂ B M hM hz hrep dense
  let J := 12*M*L*4^(3*(k+1))
  let C := 6*M^2*J
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h₁ B M hM hz hrep dense (2*C))
  obtain ⟨b,hb⟩ := eventually_atTop.1 dense
  obtain ⟨H,hH,small⟩ := hfin J (2*C) (a+b+C+1)
  let S := (Ioc (L*H) (J*H)).filter (· ∈ B)
  have pop : H ≤ C * ((range H).filter (fun d => 0 < d ∧
      k ≤ (S.filter fun x => x+d ∈ S).card)).card :=
    popular_gaps k hM hL (by omega : 0 < H) (fun n => (hrep n).2)
      (fun N => (hsand N).2) (fun N h => hb N (by omega)) (by omega : C ≤ H)
  have sum := pop.trans (Nat.mul_le_mul_left C (split_gaps B S k H))
  have rare := ha H (by omega)
  dsimp only at small
  unfold S at sum
  rw [mul_add] at sum
  rw [mul_assoc] at rare small
  omega

end OMA.R_Erdos28_erdos_28_R2_H2_R2
