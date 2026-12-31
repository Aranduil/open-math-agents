import OMAReductions.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1

-- Reduction arxiv-2107.09838.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Cube-Oakley

namespace OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

open Finset Filter Topology

/-!
# A partial matching bound on opposite vertices

The first problem is discrete. Each vertex has integer labels b, m, d, v.
A match x → y scores (d(x)−d(y))m(y) − (v(x)−v(y))b(x). Each vertex may
send and receive once. Skipping vertices is allowed. Long jumps are essential:
on three bits take d = b the indicator of ranks zero and one, and v = m = 1.
The required score is four, but single-bit moves can pay at most three.

The second problem is finite convex separation, independent of the cube.
The convex hull of partial matchings is a set of admissible matrices.
If no matrix works, separating the finitely many lower-set tests should
give two antitone prices. A strict separator against finitely many matchings
can be rounded and rescaled to integer prices.

We prove the bridge. Glue matchings of faces with the same free coordinates.
Averaging over all choices of free coordinates visits every ordered pair once.
The finite set of matchings also lets us pass from integer labels to real
labels by a limit. A witness from separation would violate that bound.
-/

/-- Opposite vertices, with all coordinates flipped. Only integer data occur.
The coercions allow signed subtraction, including when a price vanishes. -/
def H1 : Prop := by
  classical
  exact ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    let X := ι → Bool
    ∀ b m d v : X → ℕ, Antitone b → Antitone m → Antitone d → Antitone v →
    (∀ x, b x ≤ m x) →
    let k := fun x => (m x : ℝ) - b x
    let c := fun (x : X) i => !(x i)
    ∃ P : X → X → Bool,
      (∀ x y, P x y = true → x ≤ y) ∧
      (∀ x y z, P x y = true → P x z = true → y = z) ∧
      (∀ x y z, P x z = true → P y z = true → x = y) ∧
      (∑ x, ((d x : ℝ) * (k (c x) - k x) + (v x : ℝ) * ((b (c x) : ℝ) - b x))) ≤
      ∑ x, ∑ y, if P x y then
        ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x else 0

/-- A separating pair of prices for a finite order. -/
def H2 : Prop := by
  classical
  exact ∀ (X : Type) [Fintype X] [Nonempty X] [PartialOrder X],
    let E := fun f : X → ℝ => (∑ x, f x) / Fintype.card X
    ∀ b m : X → ℝ, Antitone b → Antitone m → (∀ x, 0 ≤ b x) → (∀ x, b x ≤ m x) →
    (¬∃ W : X → X → ℝ,
      (∀ i j, 0 ≤ W i j) ∧
      (∀ i j, ¬ i ≤ j → W i j = 0) ∧
      (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
      (∀ f : X → ℝ, Antitone f →
        E f * E m + E (fun i => f i * b i) ≤
          E (fun i => f i * m i) + E f * E b +
          E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
      (∀ f : X → ℝ, Antitone f →
        E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
          E (fun i => f i * b i))) →
    let k := fun x => m x - b x
    ∃ d v : X → ℕ, Antitone d ∧ Antitone v ∧
      ∀ P : X → X → Bool, (∀ x y, P x y = true → x ≤ y) →
      (∀ x y z, P x y = true → P x z = true → y = z) →
      (∀ x y z, P x z = true → P y z = true → x = y) →
      (Fintype.card X : ℝ) * (∑ x, ∑ y, if P x y then
        ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x else 0) <
      ∑ x, ∑ y, ((d x : ℝ) * (k y - k x) + (v x : ℝ) * (b y - b x))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Combine partial matchings of disjoint fibers. -/
private theorem glue {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [LE X]
    (e : X ≃ A × B) (r : X → ℝ) (c : X → X → ℝ)
    (piece : ∀ a : A, ∃ P : B → B → Bool,
      (∀ x y, P x y = true → e.symm (a,x) ≤ e.symm (a,y)) ∧
      (∀ x y z, P x y = true → P x z = true → y = z) ∧
      (∀ x y z, P x z = true → P y z = true → x = y) ∧
      (∑ x, r (e.symm (a,x))) ≤
        ∑ x, ∑ y, if P x y then c (e.symm (a,x)) (e.symm (a,y)) else 0) :
    ∃ P : X → X → Bool,
      (∀ x y, P x y = true → x ≤ y) ∧
      (∀ x y z, P x y = true → P x z = true → y = z) ∧
      (∀ x y z, P x z = true → P y z = true → x = y) ∧
      (∑ x, r x) ≤ ∑ x, ∑ y, if P x y then c x y else 0 := by
  classical
  choose M hm using piece
  let P := fun (x y : X) => if (e x).1 = (e y).1 then M (e x).1 (e x).2 (e y).2 else false
  have hp (x y : X) (p : P x y = true) :
      (e x).1 = (e y).1 ∧ M (e x).1 (e x).2 (e y).2 = true := by
    unfold P at p
    split at p
    · exact ⟨by assumption, p⟩
    · contradiction
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨a,m⟩ := hp x y h
    have t := (hm (e x).1).1 _ _ m
    conv_rhs at t => rw [a]
    simpa using t
  · intro x y z h g
    obtain ⟨a,m⟩ := hp x y h
    obtain ⟨b,n⟩ := hp x z g
    exact e.injective (Prod.ext (a.symm.trans b) ((hm _).2.1 _ _ _ m n))
  · intro x y z h g
    obtain ⟨a,m⟩ := hp x z h
    obtain ⟨b,n⟩ := hp y z g
    rw [a] at m
    rw [b] at n
    exact e.injective (Prod.ext (a.trans b.symm) ((hm _).2.2.1 _ _ _ m n))
  · rw [← e.symm.sum_comp r, ← e.symm.sum_comp (fun x => ∑ y, if P x y then c x y else 0),
        Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply sum_le_sum
    intro a _
    apply (hm a).2.2.2.trans
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    rw [← e.symm.sum_comp (fun y => if P (e.symm (a,x)) y then c (e.symm (a,x)) y else 0),
      Fintype.sum_prod_type]
    symm
    rw [sum_eq_single a]
    · simp [P]
    · intro a' _ ne
      simp [P,Ne.symm ne]
    · simp

/-- The unfrozen coordinates form a smaller cube. -/
private theorem for_mask (opp : H1) (b m d v : (ι → Bool) → ℕ)
    (hb : Antitone b) (hm : Antitone m) (hd : Antitone d) (hv : Antitone v)
    (bm : ∀ x, b x ≤ m x) (u : ι → Bool) :
    let flip := fun (x : ι → Bool) i => if u i then !(x i) else x i
    let k := fun x => (m x : ℝ) - b x
    ∃ P : (ι → Bool) → (ι → Bool) → Bool,
      (∀ x y, P x y = true → x ≤ y) ∧
      (∀ x y z, P x y = true → P x z = true → y = z) ∧
      (∀ x y z, P x z = true → P y z = true → x = y) ∧
      (∑ x, ((d x : ℝ) * (k (flip x) - k x) + (v x : ℝ) * ((b (flip x) : ℝ) - b x))) ≤
      ∑ x, ∑ y, if P x y then
        ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x else 0 := by
  classical
  intro flip k
  let p := fun i => u i = false
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  apply glue e
  intro a
  let g := fun (x : {i // ¬p i} → Bool) => e.symm (a,x)
  have mg : Monotone g := by
    intro x y h i
    unfold g e
    rw [Equiv.piEquivPiSubtypeProd_symm_apply,Equiv.piEquivPiSubtypeProd_symm_apply]
    split
    · exact le_rfl
    · exact h _
  have gf (x : {i // ¬p i} → Bool) : g (fun j => !(x j)) = flip (g x) := by
    funext i
    unfold g e flip
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
    by_cases w : p i
    · rw [dif_pos w,dif_pos w,show u i = false from w]
      rfl
    · rw [dif_neg w,dif_neg w,show u i = true from Bool.eq_true_of_not_eq_false w]
      rfl
  obtain ⟨P,up,row,col,score⟩ := opp {i // ¬p i} (b ∘ g) (m ∘ g) (d ∘ g) (v ∘ g)
    (hb.comp_monotone mg) (hm.comp_monotone mg) (hd.comp_monotone mg)
    (hv.comp_monotone mg) (fun x => bm (g x))
  refine ⟨P, fun x y f => mg (up x y f), row,col,?_⟩
  simp only [Function.comp_apply,gf] at score
  exact score

/-- For each fixed x, choosing a set of flipped coordinates visits each y once. -/
private theorem masks (r : (ι → Bool) → (ι → Bool) → ℝ) :
    ∃ u : ι → Bool, (∑ x, ∑ y, r x y) ≤ (Fintype.card (ι → Bool) : ℝ) *
      (∑ x, r x (fun i => if u i then !(x i) else x i)) := by
  let flip := fun (x u : ι → Bool) i => if u i then !(x i) else x i
  have p (x : ι → Bool) : Function.Involutive (flip x) := by
    intro u
    funext i
    have idb (a b : Bool) :
        (if (if b then !a else a) then !a else a) = b := by
      cases a <;> cases b <;> rfl
    exact idb (x i) (u i)
  let F := fun u => ∑ x, r x (flip x u)
  obtain ⟨u,_,hu⟩ := exists_max_image univ F univ_nonempty
  refine ⟨u, ?_⟩
  calc
    _ = ∑ x, ∑ a, r x (flip x a) := sum_congr rfl fun x _ =>
      (Equiv.sum_comp ((p x).toPerm (flip x)) (r x)).symm
    _ = ∑ a, F a := sum_comm
    _ ≤ ∑ _a : ι → Bool, F u := sum_le_sum fun a ha => hu a ha
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- One feasible matching suffices for this particular pair of prices. -/
private theorem discrete (opp : H1) (b m d v : (ι → Bool) → ℕ)
    (hb : Antitone b) (hm : Antitone m) (hd : Antitone d) (hv : Antitone v)
    (bm : ∀ x, b x ≤ m x) :
    let k := fun x => (m x : ℝ) - b x
    ∃ P : (ι → Bool) → (ι → Bool) → Bool,
      (∀ x y, P x y = true → x ≤ y) ∧
      (∀ x y z, P x y = true → P x z = true → y = z) ∧
      (∀ x y z, P x z = true → P y z = true → x = y) ∧
      (∑ x, ∑ y, ((d x : ℝ) * (k y - k x) + (v x : ℝ) * ((b y : ℝ) - b x))) ≤
      (Fintype.card (ι → Bool) : ℝ) * (∑ x, ∑ y, if P x y then
        ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x else 0) := by
  intro k
  obtain ⟨u,hu⟩ := masks fun x y =>
    (d x : ℝ) * (k y - k x) + (v x : ℝ) * ((b y : ℝ) - b x)
  obtain ⟨P,p,q,r,z⟩ := for_mask opp b m d v hb hm hd hv bm u
  exact ⟨P,p,q,r,hu.trans (mul_le_mul_of_nonneg_left z (by positivity))⟩

private theorem floor_grid (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊(n:ℝ)*a⌋₊ : ℝ)/n) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with e|h
  · subst a
    simp
  have t : Tendsto (fun n : ℕ => (n:ℝ) * a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h
  have l := (tendsto_nat_floor_div_atTop.comp t).mul_const a
  rw [one_mul] at l
  refine l.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply]
  rw [← div_div, div_mul_cancel₀ _ h.ne']

/-- Finitely many matchings suffice at the limit. The prices d and v stay fixed. -/
private theorem real_labels (opp : H1) (b m : (ι → Bool) → ℝ) (d v : (ι → Bool) → ℕ)
    (hb : Antitone b) (hm : Antitone m) (hd : Antitone d) (hv : Antitone v)
    (nb : ∀ x, 0 ≤ b x) (bm : ∀ x, b x ≤ m x) :
    let k := fun x => m x - b x
    ∃ P : (ι → Bool) → (ι → Bool) → Bool,
      (∀ x y, P x y = true → x ≤ y) ∧
      (∀ x y z, P x y = true → P x z = true → y = z) ∧
      (∀ x y z, P x z = true → P y z = true → x = y) ∧
      (∑ x, ∑ y, ((d x : ℝ) * (k y - k x) + (v x : ℝ) * (b y - b x))) ≤
      (Fintype.card (ι → Bool) : ℝ) * (∑ x, ∑ y, if P x y then
        ((d x : ℝ) - d y) * m y - ((v x : ℝ) - v y) * b x else 0) := by
  classical
  intro k
  let X := ι → Bool
  let R := fun P : X → X → Bool =>
    (∀ x y, P x y = true → x ≤ y) ∧
    (∀ x y z, P x y = true → P x z = true → y = z) ∧
    (∀ x y z, P x z = true → P y z = true → x = y)
  let A := fun f g : X → ℝ => ∑ x, ∑ y,
    ((d x : ℝ) * ((g y - f y) - (g x - f x)) + (v x : ℝ) * (f y - f x))
  let B := fun (P : X → X → Bool) (f g : X → ℝ) => (Fintype.card X : ℝ) *
    (∑ x, ∑ y, if P x y then ((d x : ℝ) - d y) * g y - ((v x : ℝ) - v y) * f x else 0)
  let F := fun (n : ℕ) (x : X) => ⌊(n : ℝ) * b x⌋₊
  let G := fun (n : ℕ) (x : X) => ⌊(n : ℝ) * m x⌋₊
  let f := fun n x => (F n x : ℝ) / n
  let g := fun n x => (G n x : ℝ) / n
  have casesN : ∃ᶠ n in atTop, ∃ P, R P ∧ A (f n) (g n) ≤ B P (f n) (g n) := by
    apply Eventually.frequently
    filter_upwards with n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    obtain ⟨P,u,w,z,l⟩ := discrete opp (F n) (G n) d v
      (fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left (hb h) hn))
      (fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left (hm h) hn))
      hd hv (fun x => Nat.floor_mono (mul_le_mul_of_nonneg_left (bm x) hn))
    refine ⟨P, ⟨u,w,z⟩, ?_⟩
    have aux (c : Prop) [Decidable c] (a : ℝ) :
        (if c then a / n else 0) = (if c then a else 0) / n := by split <;> simp
    simp only [A,B,f,g,div_sub_div_same,← mul_div_assoc,← add_div,aux,← sum_div]
    exact div_le_div_of_nonneg_right l hn
  obtain ⟨P,hP⟩ := frequently_exists.mp casesN
  obtain ⟨_,r,_⟩ := hP.exists
  refine ⟨P,r.1,r.2.1,r.2.2,?_⟩
  have hf (x : X) : Tendsto (fun n => f n x) atTop (𝓝 (b x)) := floor_grid _ (nb x)
  have hg (x : X) : Tendsto (fun n => g n x) atTop (𝓝 (m x)) :=
    floor_grid _ ((nb x).trans (bm x))
  have ha : Tendsto (fun n => A (f n) (g n)) atTop (𝓝 (A b m)) := by
    apply tendsto_finsetSum
    intro x _
    apply tendsto_finsetSum
    intro y _
    exact ((((hg y).sub (hf y)).sub ((hg x).sub (hf x))).const_mul _).add
      (((hf y).sub (hf x)).const_mul _)
  have hc : Tendsto (fun n => B P (f n) (g n)) atTop (𝓝 (B P b m)) := by
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro x _
    apply tendsto_finsetSum
    intro y _
    by_cases p : P x y = true
    · simp only [p, if_true]
      exact ((hg y).const_mul _).sub ((hf x).const_mul _)
    · simp only [p]
      exact tendsto_const_nhds
  exact le_of_tendsto_of_tendsto_of_frequently ha hc (hP.mono fun _ h => h.2)

end

/-- The resulting matrix works simultaneously for all antitone real tests. -/
theorem transport (opp : H1) (sep : H2)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b m : (ι → Bool) → ℝ) (C : ℝ)
    (hc : 0 < C) (hb : Antitone b) (hm : Antitone m)
    (nb : ∀ i, 0 ≤ b i) (bm : ∀ i, C * b i ≤ m i) :
    let X := ι → Bool
    let E := fun f : X → ℝ => (∑ x, f x) / (2:ℝ)^Fintype.card ι
    ∃ W : X → X → ℝ,
      (∀ i j, 0 ≤ W i j) ∧
      (∀ i j, ¬ i ≤ j → W i j = 0) ∧
      (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
      (∀ f : X → ℝ, Antitone f →
        E f * E m + C * E (fun i => f i * b i) ≤
          E (fun i => f i * m i) + C * E f * E b +
          E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
      (∀ f : X → ℝ, Antitone f →
        E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
          E (fun i => f i * b i)) := by
  classical
  intro X E
  let a := fun i => C * b i
  have ha : Antitone a := fun _ _ h => mul_le_mul_of_nonneg_left (hb h) hc.le
  have an (i) : 0 ≤ a i := mul_nonneg hc.le (nb i)
  have en (f : X → ℝ) : (∑ i, f i) / (Fintype.card X : ℝ) = E f := by
    simp [X,E]
  have scale (f : X → ℝ) : E (fun i => C * f i) = C * E f := by
    simp only [E,← mul_sum,mul_div_assoc]
  have right (f : X → ℝ) : E (fun i => f i * a i) = C * E (fun i => f i * b i) := by
    simp only [a,mul_left_comm _ C,scale]
  by_contra no
  have h := sep X a m ha hm an bm
  simp only [en] at h
  have prices := h (by
    rintro ⟨W,pos,supp,row,col,gain,cost⟩
    apply no
    refine ⟨W,pos,supp,row,col,?_,?_⟩
    · intro f hf
      have t := gain f hf
      rw [right,show E a = C * E b from scale b,← mul_assoc,mul_comm (E f) C] at t
      exact t
    · intro f hf
      have t := cost f hf
      have eq (i : X) : E (fun j => W i j * ((f i - f j) * a i)) =
          C * E (fun j => W i j * ((f i - f j) * b i)) := by
        simp only [a,mul_left_comm _ C,scale]
      simp_rw [eq,scale,right,show E a = C * E b from scale b] at t
      apply (mul_le_mul_iff_right₀ hc).mp
      rw [mul_add,mul_left_comm C (E f)]
      exact t)
  obtain ⟨d,v,hd,hv,low⟩ := prices
  obtain ⟨P,u,w,z,t⟩ := real_labels opp a m d v ha hm hd hv an bm
  exact (low P u w z).not_ge t

/-- Positive association deals with the degenerate normalization. -/
private theorem associated {ι : Type} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    let E := fun h : (ι → Bool) → ℝ => (∑ x, h x) / (2:ℝ)^Fintype.card ι
    E f * E g ≤ E (fun x => f x * g x) := by
  intro E
  have h := four_functions_theorem_univ f g (fun x => f x * g x) (fun _ => (1:ℝ))
    hn hm (fun x => mul_nonneg (hn x) (hm x)) (fun _ => zero_le_one)
    (fun x y => by
      rw [mul_one]
      exact mul_le_mul (hf inf_le_left) (hg inf_le_right) (hm _) (hn _))
  simp at h
  unfold E
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (mul_assoc ..)

theorem main : H1 → H2 → OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro opp sep ι _ _ _ X E d b v m _ C hc nd nb dv bm ad ab av am
    _ _ _ _ _ _ _ no _ L K gap
  exfalso
  rcases hc.eq_or_lt with h|h
  · have al : Antitone L := by
      intro i j hij
      apply Real.sqrt_le_sqrt
      exact mul_le_mul (ad hij) (by simpa [← h] using av hij)
        (sub_nonneg.mpr (dv j)) (nd i)
    have ak : Antitone K := by
      intro i j hij
      apply Real.sqrt_le_sqrt
      exact mul_le_mul (ab hij) (by simpa [← h] using am hij)
        (sub_nonneg.mpr (bm j)) (nb i)
    exact gap.not_ge (associated L K (fun _ => Real.sqrt_nonneg _)
      (fun _ => Real.sqrt_nonneg _) al ak)
  · exact no (transport opp sep b m C h ab am nb bm)

end OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1
