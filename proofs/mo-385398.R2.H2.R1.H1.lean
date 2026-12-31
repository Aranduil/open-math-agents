import OMAReductions.R_mo_385398_R2_H2_R1

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/348162 (@a458312)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/307718 (@FelixDou)

/-!
# Proof of mo-385398.R2.H2.R1.H1

We establish the integer cut normalization for MO 385398 after deleting all
odd prime-power weights W:

1. From the merged ternary determinant identity (mo-385398.R2.H1) and the
   binomial cut expansion (mo-385398.R3), we derive the full integer
   normalization over all valid permutation pairs (a, b).
2. We encode each valid pair (a, b) as an alternating vertex list decomposed
   into minimal positive-edge blocks (cut at zero edges).
3. Swapping the first two U-ended odd blocks yields a weight-preserving
   sign-reversing involution on all pairs with at least two U-ended odd blocks.
4. For pairs with odd prime-power weight W = p^k and fewer than two U-ended
   odd blocks, every non-zero block has even length and classifies into
   isolated pairs, a unique 1-to-1 block, and B-blocks. Moving the zero
   blocks to the front and evaluating the base permutation sign shows that
   toggling the minimum split prime power L0 between interior and B-block
   boundary roles is a weight-preserving sign-reversing involution.
5. Combining both involutions proves that the odd prime-power contribution
   vanishes identically for every n.
-/


-- Credit: @ordinarybob
-- Adapts VPath ternary filter from proofs/mo-385398.R2.H1.lean (@a458312)
-- and cut expansion from reductions/mo-385398.R3.lean (@FelixDou, @ihor-sokoliuk, @KoaOkano).

/-
# Proof of mo-385398.R2.H2.R1.H1

Combines the merged ternary filter identity (`mo-385398.R2.H1`) with the
cut-expansion formula (`mo-385398.R3.expanded`) specialized at `x i = i + 1`,
and cancels all odd prime-power weights via two sign-reversing involutions:
(1) swapping the first two odd U-ended blocks, and
(2) toggling the smallest split odd prime power between paired and broken states.
-/

namespace VPath
open Finset Matrix Equiv
noncomputable section
open scoped Classical

section
variable {V : Type} [Fintype V] [DecidableEq V]

def freq (p : V → V) (x : V) : ℕ := ∑ i, if p i = x then 1 else 0
lemma freq_total (p : V → V) : ∑ x, freq p x = Fintype.card V := by
  unfold freq
  rw [sum_comm]
  simp
lemma freq_zero (p : V → V) (x : V) : freq p x = 0 ↔ ¬∃ i, p i = x := by
  simp [freq]
lemma freq_mod {p q : V → V}
    (h : ∀ c : V → ZMod 3, ∑ i, c (p i) = ∑ i, c (q i)) (x : V) :
    freq p x % 3 = freq q x % 3 := by
  have e : (freq p x : ZMod 3) = (freq q x : ZMod 3) := by
    simpa [freq] using h (fun y => if y=x then 1 else 0)
  simpa only [ZMod.val_natCast] using congrArg ZMod.val e

/-- Adding an edge from the terminal to the root gives equal numbers of edges and vertices. -/
lemma bij_of_balanced {p q : V → V}
    (hit : ∀ x, (∃ i, p i=x) ∨ ∃ i, q i=x)
    (h : ∀ c : V → ZMod 3, ∑ i, c (p i) = ∑ i, c (q i)) :
    Function.Bijective p ∧ Function.Bijective q := by
  have pos (x : V) : 0 < freq p x + freq q x := by
    rcases hit x with k|k
    · have h₁ : freq p x ≠ 0 := fun h₀ => (freq_zero _ _).mp h₀ k
      omega
    · have h₂ : freq q x ≠ 0 := fun h₀ => (freq_zero _ _).mp h₀ k
      omega
  have lo (x : V) (_ : x∈(univ : Finset V)) : 2 ≤ freq p x + freq q x := by
    have := pos x
    have := freq_mod h x
    omega
  have eq (x : V) : freq p x + freq q x = 2 := by
    by_contra bad
    have lt := sum_lt_sum lo ⟨x,mem_univ _,lt_of_le_of_ne (lo x (mem_univ _)) (Ne.symm bad)⟩
    rw [sum_add_distrib, freq_total, freq_total, sum_const,card_univ,smul_eq_mul] at lt
    omega
  have both (x : V) : freq p x ≠ 0 ∧ freq q x ≠ 0 := by
    have := eq x
    have := freq_mod h x
    omega
  constructor <;> refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩ <;> intro x
  · exact not_not.mp (mt (freq_zero p x).mpr (both x).1)
  · exact not_not.mp (mt (freq_zero q x).mpr (both x).2)
end

section
abbrev Edge (V : Type) := Option V × Option V
variable {V : Type} [Fintype V]
def val {R : Type} [Zero R] (x : V → R) (u : Option V) := u.elim 0 x
def energy {R : Type} [AddCommGroup R] (x : V → R) (a : Edge V) := val x a.2 - val x a.1
def Balanced (p : V → Edge V) (q : V) :=
  ∀ c : V → ZMod 3, ∑ k, energy c (p k) = c q

def tails (p : V → Edge V) (q : V) (k : Option V) := k.elim (some q) (fun i => (p i).1)
def heads (p : V → Edge V) (k : Option V) := k.elim none (fun i => (p i).2)

lemma close_cycle {p : V → Edge V} {q : V} (h : Balanced p q) (c : Option V → ZMod 3) :
    ∑ i, c (heads p i) = ∑ i, c (tails p q i) := by
  let w (i : V) := c (some i) - c none
  have e (u : Option V) : val w u = c u - c none := by cases u <;> simp [val,w]
  specialize h w
  simp only [energy,e,sub_sub_sub_cancel_right,sum_sub_distrib,w] at h
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [heads,tails,Option.elim_none,Option.elim_some]
  linear_combination h

variable [DecidableEq V]
def coeff (i : V) (a : Edge V) : ℂ :=
  (if a.2=some i then 1 else 0) - (if a.1=some i then 1 else 0)
def inc (p : V → Edge V) : Matrix V V ℂ := Matrix.of fun i k => coeff i (p k)

lemma eval_vec (x : V → ℂ) (p : V → Edge V) (k : V) :
    (x ᵥ* inc p) k = energy x (p k) := by
  have e (u : Option V) : (∑ i, x i * (if u=some i then (1:ℂ) else 0)) = val x u := by
    cases u <;> simp [val]
  simp only [vecMul,dotProduct,inc,of_apply,coeff,mul_sub,sum_sub_distrib,e,energy]


/-- An edge-invariant labelling is constant when the reduced incidence matrix is nonsingular. -/
lemma connected {p : V → Edge V} (hp : (inc p).det ≠ 0) (f : Option V → ℂ)
    (hf : ∀ i, f (p i).1 = f (p i).2) : ∀ x, f x = f none := by
  let u (i : V) := f (some i)-f none
  have e (x : Option V) : val u x = f x - f none := by cases x <;> simp [val,u]
  have z : u ᵥ* inc p = 0 ᵥ* inc p := by
    ext k
    rw [eval_vec,zero_vecMul]
    simp [energy,e,hf]
  have h := vecMul_injective_of_isUnit ((inc p).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp)) z
  intro x
  cases x with
  | none => rfl
  | some i => exact sub_eq_zero.mp (congrFun h i)

lemma cover {p : V → Edge V} (hp : (inc p).det ≠ 0) (q : V) (x : Option V) :
    (∃ i, heads p i=x) ∨ ∃ i, tails p q i=x := by
  by_contra! h
  have hx := h.1 none
  let f (z : Option V) : ℂ := if z=x then 1 else 0
  have hf (i : V) : f (p i).1=f (p i).2 := by
    have a : (p i).1≠x := h.2 (some i)
    have b : (p i).2≠x := h.1 (some i)
    simp [f,a,b]
  have := connected hp f hf x
  change none≠x at hx
  simp [f,hx] at this
end

section
variable {α : Type} [Fintype α]
def OneOrbit (p : Perm α) (a : α) : Prop :=
  ∀ f : α → ℂ, (∀ z, f z=f (p z)) → ∀ z, f z=f a

/-- A return before the cardinality would leave a proper invariant subset. -/
lemma no_return {p : Perm α} {a : α} (trans : OneOrbit p a) {d : ℕ} (hd : 0<d)
    (same : (p : α → α)^[d] a = a) : Fintype.card α ≤ d := by
  let g (i : ℕ) := (p : α → α)^[i] a
  have next (i : ℕ) : g (i+1) = p (g i) := Function.iterate_succ_apply' _ _ _
  let f (z : α) : ℂ := if ∃ i < d, g i = z then 1 else 0
  have step (z : α) : (∃ i < d, g i = z) ↔ (∃ i < d, g i = p z) := by
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases last : i+1=d
      · exact ⟨0,hd, show a = p (g i) from (same.symm.trans (by rw [← last];exact next i))⟩
      exact ⟨i+1,by omega,next _⟩
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero =>
        refine ⟨d-1,by omega,p.injective ?_⟩
        rw [← next, Nat.sub_add_cancel hd]
        exact same.trans e
      | succ i =>
        rw [next] at e
        exact ⟨i,by omega,p.injective e⟩
  have stay (z) : f z = f (p z) := by simp only [f,← step z]
  have onto : Function.Surjective (fun i : Fin d => g i.val) := by
    intro z
    have e := trans f stay z
    have e0 : ∃ i < d, g i = a := ⟨0,hd,rfl⟩
    unfold f at e
    rw [if_pos e0] at e
    split at e
    next h =>
      obtain ⟨i,hi,u⟩ := h
      exact ⟨⟨i,hi⟩,u⟩
    next => norm_num at e
  simpa using Fintype.card_le_of_surjective _ onto

lemma orbit_distinct {p : Perm α} {a : α} (trans : OneOrbit p a) {i j : ℕ}
    (hi : i < Fintype.card α) (hj : j < Fintype.card α)
    (eq : (p : α → α)^[i] a = (p : α → α)^[j] a) : i=j := by
  have lt (u v : ℕ) (h : u < v) (up : v < Fintype.card α)
      (e : (p : α → α)^[u] a = (p : α → α)^[v] a) : False := by
    have r : (p : α → α)^[v-u] a = a := by
      apply p.injective.iterate u
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le]
      exact e.symm
    have := no_return trans (show 0<v-u by omega) r
    omega
  rcases lt_trichotomy i j with u|u|u
  · exact (lt _ _ u hj eq).elim
  · exact u
  · exact (lt _ _ u hi eq.symm).elim
end

section

/-- Both endpoint maps are permutations, giving a successor permutation on the augmented vertex set. -/
lemma circuit {V : Type} [Fintype V] [DecidableEq V] {p : V → Edge V} {q : V}
    (reg : (inc p).det ≠ 0) (bal : Balanced p q) :
    ∃ (π : Perm (Option V)) (θ : Perm V), OneOrbit π none ∧
       π (some q) = none ∧ ∀ i, (p i).2 = some (θ i) ∧ π (p i).1 = (p i).2 := by
  obtain ⟨hb,ha⟩ := bij_of_balanced (cover reg q) (close_cycle bal)
  let a := Equiv.ofBijective _ ha
  let b := Equiv.ofBijective _ hb
  let π := a.symm.trans b
  have act (k) : π (tails p q k) = heads p k := by
    change b (a.symm (a k)) = b k
    rw [symm_apply_apply]
  have present (i) : ∃ v, (p i).2 = some v := by
    cases e : (p i).2 with
    | none =>
      have h := hb.1 (show heads p (some i)=heads p none from e)
      contradiction
    | some v => exact ⟨v,rfl⟩
  choose t ht using present
  have ti : Function.Injective t := by
    intro i j e
    exact Option.some.inj (hb.1 (show heads p (some i)=heads p (some j)
      from (ht i).trans ((congrArg some e).trans (ht j).symm)))
  let θ := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ti,rfl⟩)
  refine ⟨π,θ,?_,act none, fun i => ⟨ht i,act (some i)⟩⟩
  intro f hf
  apply connected reg f
  intro i
  exact (hf (p i).1).trans (congrArg f (act (some i)))

variable {n : ℕ}
abbrev N (n : ℕ) := Fin (n+1)
def prev (σ : Perm (N n)) (k : N n) : Option (N n) :=
  if h : k.val=0 then none else some (σ ⟨k.val-1,by omega⟩)

def arcs (σ τ : Perm (N n)) (k : N n) : Edge (N n) :=
  (prev σ (τ k),some (σ (τ k)))
def encode (z : Perm (N n) × Perm (N n)) :=
  (arcs z.1 z.2,z.1 (Fin.last n))

lemma order_cycle {π : Perm (Option (N n))} (h : OneOrbit π none) :
    ∃ σ : Perm (N n), ∀ k, π (prev σ k) = some (σ k) := by
  let v (k : ℕ) := (π : Option (N n) → Option (N n))^[k] none
  have sz : Fintype.card (Option (N n)) = n+2 := by simp [N]
  have oks (k : N n) : ∃ x, v (k.val+1) = some x := by
    cases e : v (k.val+1) with
    | some x => exact ⟨x,rfl⟩
    | none =>
      have := orbit_distinct h (i:=k.val+1) (j:=0) (by omega) (by omega) e
      omega
  choose a ha using oks
  have inj : Function.Injective a := by
    intro i j e
    have eq := (ha i).trans ((congrArg some e).trans (ha j).symm)
    have := orbit_distinct h (i:=i.val+1) (j:=j.val+1) (by omega) (by omega) eq
    exact Fin.ext (by omega)
  let σ := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨σ,fun k => ?_⟩
  have before : prev σ k = v k.val := by
    unfold prev
    split
    next e => rw [e]; rfl
    next e =>
      let i : N n := ⟨k.val-1,by omega⟩
      have q := ha i
      rw [show i.val+1=k.val by unfold i; simp;omega] at q
      exact q.symm
  rw [before,← show v (k.val+1)=some (σ k) from ha k]
  exact (Function.iterate_succ_apply' _ _ _).symm
end

section
variable {n : ℕ}

/-- Each surviving edge list is a Hamiltonian path with its edges in some column order. -/
theorem survive {p : N n → Edge (N n)} {q : N n}
    (reg : (inc p).det ≠ 0) (bal : Balanced p q) :
    ∃ z, encode z = (p,q) := by
  obtain ⟨π,θ,ho,hq,hw⟩ := circuit reg bal
  obtain ⟨σ,hs⟩ := order_cycle ho
  let τ := θ.trans σ.symm
  have he (k) : σ (τ k) = θ k := σ.apply_symm_apply _
  refine ⟨(σ,τ),?_⟩
  apply Prod.ext
  · change arcs σ τ=p
    funext k
    have e : some (σ (τ k)) = (p k).2 := by rw [he];exact (hw k).1.symm
    exact Prod.ext (π.injective ((hs (τ k)).trans (e.trans (hw k).2.symm))) e
  · change σ (Fin.last n)=q
    obtain ⟨i,rfl⟩ := σ.surjective q
    suffices h : i=Fin.last n by rw [h]
    by_contra ne
    have lo : i.val<n := by
      have : i.val ≠ n := fun e => ne (Fin.ext e)
      omega
    let j : N n := ⟨i.val+1,by omega⟩
    have e : prev σ j = some (σ i) := by simp [prev,j]
    have := hs j
    rw [e,hq] at this
    contradiction

lemma prev_injective (σ : Perm (N n)) : Function.Injective (prev σ) := by
  intro i j h
  unfold prev at h
  by_cases a : i.val=0 <;> by_cases b : j.val=0
  · exact Fin.ext (by omega)
  · simp [a,b] at h
  · simp [a,b] at h
  · rw [dif_neg a,dif_neg b] at h
    have := congrArg Fin.val (σ.injective (Option.some.inj h))
    exact Fin.ext (by simp at this;omega)


/-- Recover the first edge at the root and follow its successors. -/
theorem encode_injective : Function.Injective (encode (n:=n)) := by
  rintro ⟨σ,τ⟩ ⟨ρ,υ⟩ eq
  have h : arcs σ τ = arcs ρ υ := congrArg Prod.fst eq
  have path (i : N n) : ∃ j, prev σ i=prev ρ j ∧ σ i=ρ j := by
    refine ⟨υ (τ.symm i),?_⟩
    have z := congrFun h (τ.symm i)
    simp only [arcs,apply_symm_apply,Prod.mk.injEq,Option.some.injEq] at z
    exact z
  have same : σ=ρ := by
    ext i
    suffices hh : ∀ k : ℕ, ∀ j : N n, j.val=k → σ j=ρ j from
      congrArg Fin.val (hh _ i rfl)
    intro k
    induction k with
    | zero =>
      intro j e
      obtain ⟨u,hu,he⟩ := path j
      have q : prev ρ j=prev ρ u := by rw [← hu];simp [prev,e]
      rwa [← prev_injective ρ q] at he
    | succ k ih =>
      intro j e
      obtain ⟨u,hu,he⟩ := path j
      have q : prev ρ j=prev ρ u := by
        rw [← hu]
        simp only [prev, dif_neg (show j.val ≠ 0 by omega)]
        rw [ih ⟨j.val-1,by omega⟩ (by simp [e])]
      rwa [← prev_injective ρ q] at he
  subst ρ
  suffices hh : τ=υ by rw [hh]
  apply Equiv.ext
  intro k
  exact σ.injective (Option.some.inj (congrArg Prod.snd (congrFun h k)))
end

section
variable {n : ℕ}
lemma arcs_balanced (σ τ : Perm (N n)) : Balanced (arcs σ τ) (σ (Fin.last n)) := by
  intro c
  have t := Equiv.sum_comp τ (fun j => c (σ j) - val c (prev σ j))
  simp only [arcs,energy,val,Option.elim_some]
  change ∑ k, (c (σ (τ k))-val c (prev σ (τ k))) = _
  rw [t,sum_sub_distrib,Fin.sum_univ_castSucc (fun i => c (σ i)),
    Fin.sum_univ_succ (fun i => val c (prev σ i))]
  simp [val,prev]
  exact add_sub_cancel_left _ _

def stair (n : ℕ) : Matrix (N n) (N n) ℂ :=
  Matrix.of fun i j => (if j=i then 1 else 0) - (if i.val+1=j.val then 1 else 0)
lemma stair_det (n : ℕ) : (stair n).det = 1 := by
  have h : (stair n).IsUpperTriangular := by
    intro i j h
    change j < i at h
    have l : j.val < i.val := h
    simp [stair, ne_of_lt h,show i.val+1≠j.val by omega]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [stair]
lemma coeff_arc (σ : Perm (N n)) (i j : N n) :
    coeff i (prev σ j,some (σ j)) = stair n (σ.symm i) j := by
  have e : σ j=i ↔ j=σ.symm i := by rw [← σ.eq_symm_apply]
  have z : prev σ j=some i ↔ (σ.symm i).val+1=j.val := by
    unfold prev
    split
    next h => simp [h]
    next h =>
      rw [Option.some.injEq, ← σ.eq_symm_apply, Fin.ext_iff]
      simp only
      omega
  simp only [coeff,stair,of_apply,Option.some.injEq,e,z]

def signC {α : Type} [DecidableEq α] [Fintype α] (σ : Perm α) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- In path order the incidence matrix is upper triangular with unit diagonal. -/
lemma arcs_det (σ τ : Perm (N n)) : (inc (arcs σ τ)).det = signC σ * signC τ := by
  have h : inc (arcs σ τ) = ((stair n).submatrix id τ).submatrix σ.symm id := by
    ext i j
    exact coeff_arc σ i (τ j)
  rw [h,Matrix.det_permute,Matrix.det_permute',stair_det]
  simp [signC]
end

section
abbrev Colour := ZMod 3
def ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(3:ℕ))
lemma primitive : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
def phase (x : Colour) : ℂ := ω^x.val
lemma phase_zero : phase 0 = 1 := by simp [phase]
lemma phase_eq (x : Colour) : phase x=1 ↔ x=0 := by
  rw [phase, primitive.pow_eq_one_iff_dvd]
  decide +revert
lemma phase_add (x y : Colour) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [ZMod.val_add,← pow_add]
  set m := x.val+y.val
  conv_rhs => rw [← Nat.mod_add_div m 3,pow_add,pow_mul,primitive.pow_eq_one,one_pow,mul_one]
lemma phase_prod {I : Type} (s : Finset I) (x : I → Colour) :
    (∏ i ∈ s, phase (x i)) = phase (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i s h ih => rw [prod_insert h,sum_insert h,phase_add,ih]

def skew (d : Colour) : ℤ := if d=0 then 0 else if d=1 then 1 else -1
def symmW (d : Colour) : ℤ := if d=0 then 2 else -1
def scale : ℂ := ω-ω^2
lemma cube_id : ω^2+ω = -1 := by
  have ne : ω-1≠0 := sub_ne_zero.mpr (primitive.ne_one (by decide))
  apply mul_left_cancel₀ ne
  linear_combination primitive.pow_eq_one
lemma scale_sq : scale^2 = -3 := by
  unfold scale
  rw [show ω^2= -1-ω by linear_combination cube_id]
  linear_combination 4*cube_id

lemma color_cases (x : Colour) : x=0 ∨ x=1 ∨ x= -1 := by decide +revert
lemma phase_minus (x : Colour) : phase x - phase (-x) = scale * (skew x : ℂ) := by
  have z : phase 1=ω := by rw [phase,show (1:Colour).val=1 by decide,pow_one]
  have w : phase (-1)=ω^2 := by rw [phase,show (-1:Colour).val=2 by decide]
  rcases color_cases x with rfl|rfl|rfl <;>
    simp [skew,scale,z,w,show (-1:Colour)≠1 by decide]
lemma phase_plus (x : Colour) : phase x + phase (-x) = (symmW x : ℂ) := by
  have z : phase 1=ω := by rw [phase,show (1:Colour).val=1 by decide,pow_one]
  have w : phase (-1)=ω^2 := by rw [phase,show (-1:Colour).val=2 by decide]
  rcases color_cases x with rfl|rfl|rfl <;>
    norm_num [symmW,z,w,phase_zero] <;> linear_combination cube_id
end

section
variable {V : Type} [Fintype V]
def residue (c : V → Colour) (p : V → Edge V) (q : V) : Colour :=
  (∑ k, energy c (p k)) - c q
lemma residue_add (c d : V → Colour) (p : V → Edge V) (q : V) :
    residue (c+d) p q = residue c p q + residue d p q := by
  have e (u : Option V) : val (c+d) u = val c u + val d u := by cases u <;> simp [val]
  have g (k : V) : energy (c+d) (p k) = energy c (p k)+energy d (p k) := by
    simp only [energy,e]
    abel
  simp only [residue,Pi.add_apply,g,sum_add_distrib]
  abel

variable [DecidableEq V]

/-- Translating by any colouring with nonzero residue annihilates the sum. -/
theorem orthogonal (p : V → Edge V) (q : V) :
    ∑ c : V → Colour, phase (residue c p q) =
      if Balanced p q then (3:ℂ)^Fintype.card V else 0 := by
  split
  next b =>
    have zero (c : V → Colour) : residue c p q = 0 := sub_eq_zero.mpr (b c)
    simp [zero,phase_zero,Colour,ZMod.card]
  next bad =>
    unfold Balanced at bad
    push Not at bad
    obtain ⟨d,hd⟩ := bad
    have ne : phase (residue d p q) ≠ 1 :=
      mt (phase_eq _).mp (sub_ne_zero.mpr hd)
    have e := Equiv.sum_comp (Equiv.addLeft d) (fun c => phase (residue c p q))
    simp only [Equiv.coe_addLeft,residue_add,phase_add,← Finset.mul_sum] at e
    exact (mul_eq_zero.mp (show (phase (residue d p q)-1) *
      (∑ c : V → Colour, phase (residue c p q)) = 0 by rw [sub_mul,one_mul,e,sub_self])).resolve_left
      (sub_ne_zero.mpr ne)
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
def mix (h : V → Edge V → ℂ) : Matrix V V ℂ :=
  Matrix.of fun i k => ∑ a, coeff i a * h k a


/-- Column multilinearity with one directed edge per column. -/
lemma expand (h : V → Edge V → ℂ) :
    (mix h).det = ∑ p : V → Edge V, (inc p).det * ∏ k, h k (p k) := by
  rw [Matrix.det_apply']
  simp only [mix,of_apply]
  have f (σ : Perm V) :
      ∏ k, ∑ a, coeff (σ k) a * h k a =
      ∑ p : V → Edge V, (∏ k, coeff (σ k) (p k)) * ∏ k, h k (p k) := by
    rw [Fintype.prod_sum]
    simp_rw [prod_mul_distrib]
  simp_rw [f,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [Matrix.det_apply',Finset.sum_mul]
  simp only [inc,of_apply,mul_assoc]
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
def colored (h : V → Edge V → ℂ) (c : V → Colour) :=
  mix (fun k a => phase (energy c a) * h k a)
def weight (c : V → Colour) : ℂ := ∑ q, phase (-c q)

def contribution (h : V → Edge V → ℂ) (y : (V → Edge V) × V) : ℂ :=
  if Balanced y.1 y.2 then (inc y.1).det * ∏ k, h k (y.1 k) else 0

lemma expand_colored (h : V → Edge V → ℂ) (c : V → Colour) :
    weight c * (colored h c).det =
    ∑ y : (V → Edge V) × V, phase (residue c y.1 y.2) *
      ((inc y.1).det * ∏ k, h k (y.1 k)) := by
  rw [colored,expand,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  rw [weight,Finset.sum_mul]
  apply sum_congr rfl
  intro q _
  simp only [residue,sub_eq_add_neg,phase_add,prod_mul_distrib]
  rw [phase_prod]
  ring

theorem weighted (h : V → Edge V → ℂ) :
    ∑ c, weight c * (colored h c).det =
    (3:ℂ)^Fintype.card V * ∑ y : (V → Edge V) × V, contribution h y := by
  simp_rw [expand_colored]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← Finset.sum_mul,orthogonal y.1 y.2]
  unfold contribution
  split <;> simp
end

section
variable {n : ℕ}

def matrixOfPath (h : N n → Edge (N n) → ℂ) (σ : Perm (N n)) : Matrix (N n) (N n) ℂ :=
  Matrix.of fun i k => h k (prev σ i,some (σ i))

lemma fill (h : N n → Edge (N n) → ℂ) :
    ∑ y, contribution h y = ∑ z : Perm (N n) × Perm (N n), contribution h (encode z) := by
  symm
  apply Fintype.sum_of_injective encode encode_injective
  · rintro ⟨p,q⟩ out
    by_cases b : Balanced p q
    · have h0 : (inc p).det=0 := by
        by_contra reg
        exact out (survive reg b)
      simp [contribution,h0]
    · simp [contribution,b]
  · intro; rfl


/-- The character identity also works for arbitrary complex weights on ordered edges. -/
theorem path_formula (h : N n → Edge (N n) → ℂ) :
    ∑ c, weight c * (colored h c).det =
    (3:ℂ)^(n+1) * ∑ σ, signC σ * (matrixOfPath h σ).det := by
  rw [weighted,fill,Fintype.sum_prod_type,show Fintype.card (N n)=n+1 from Fintype.card_fin _]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [Matrix.det_apply',Finset.mul_sum]
  apply sum_congr rfl
  intro τ _
  simp only [contribution,encode,if_pos (arcs_balanced σ τ),arcs_det,arcs,
    matrixOfPath,of_apply,signC,mul_assoc]
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
lemma mix_entry (h : V → Edge V → ℂ) (i k : V) :
    mix h i k = ∑ u, (h k (u,some i) - h k (some i,u)) := by
  simp only [mix,of_apply,Fintype.sum_prod_type,coeff,sub_mul,sum_sub_distrib]
  simp [ite_mul]

def flipVal (r : Bool) (x : Colour) : Colour := if r then -x else x
def factor (r : Bool) : ℂ := if r then -scale else scale
def colScale (r : Bool) (k : ℕ) : ℂ := if Even k then factor r else 1
def part (d : Colour) (k : ℕ) : ℤ := if Even k then skew d else symmW d

lemma eval_pair (r : Bool) (x : ℂ) (d : Colour) (k : ℕ) :
    phase (flipVal r d)*x^k-phase (-(flipVal r d))*(-x)^k =
      colScale r k * ((part d k : ℂ)*x^k) := by
  by_cases even : Even k
  · rw [even.neg_pow,← sub_mul]
    cases r
    · simp [part,colScale,even,factor,flipVal,phase_minus,mul_assoc]
    · simp only [part,colScale,even,if_true,factor,flipVal,neg_neg]
      linear_combination -(x^k) * phase_minus d
  · have odd := Nat.not_even_iff_odd.mp even
    rw [odd.neg_pow,mul_neg,sub_neg_eq_add,← add_mul]
    simp only [part,colScale,if_neg even,one_mul]
    cases r
    · exact congrArg (· * x^k) (phase_plus d)
    · simp only [flipVal,if_true,neg_neg]
      rw [add_comm,phase_plus]

variable {n : ℕ}
def powers (x : N n → ℤ) (k : N n) (e : Edge (N n)) := ((energy x e : ℤ) : ℂ)^k.val
def integral (x : N n → ℤ) (c : N n → Colour) : Matrix (N n) (N n) ℤ :=
  Matrix.of fun i k =>
    ∑ u : Option (N n), part (c i - val c u) k.val * (x i - val x u)^k.val

lemma colored_entry (x : N n → ℤ) (c : N n → Colour) (r : Bool) (i k : N n) :
    colored (powers x) (flipVal r ∘ c) i k = colScale r k.val * (integral x c i k : ℂ) := by
  rw [colored,mix_entry,integral,of_apply,Int.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  have f : energy (flipVal r ∘ c) (u,some i) = flipVal r (c i - val c u) := by
    cases u <;> cases r <;> simp [energy,flipVal,val]; abel
  have g : energy (flipVal r ∘ c) (some i,u) = -flipVal r (c i - val c u) := by
    rw [← f]
    simp only [energy,neg_sub]
  have z : energy x (some i,u) = -(x i - val x u) := by simp [energy,val]
  have t : energy x (u,some i) = x i - val x u := rfl
  simp only [f,g,powers,z,t,Int.cast_neg,Int.cast_mul,Int.cast_pow]
  exact eval_pair _ _ _ _
end

section
lemma scale_prod (r : Bool) (m : ℕ) :
    ∏ k : Fin m, colScale r k.val = factor r ^ ((m+1)/2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih,colScale]
    by_cases h : Even m
    · obtain ⟨j,rfl⟩ := h
      rw [if_pos (show Even (j+j) from ⟨j,rfl⟩),
        show (j+j+1+1)/2=(j+j+1)/2+1 by omega,pow_succ]
    · have h' := Nat.not_even_iff_odd.mp h
      obtain ⟨j,rfl⟩ := h'
      rw [if_neg h,mul_one]
      congr 1; omega
variable {n : ℕ}

/-- The even columns carry a common factor whose square is minus three. -/
lemma colored_det (x : N n → ℤ) (c : N n → Colour) (r : Bool) :
    (colored (powers x) (flipVal r ∘ c)).det =
    factor r ^ ((n+2)/2) * ((integral x c).det : ℂ) := by
  let d : N n → ℂ := fun k => colScale r k.val
  have h : colored (powers x) (flipVal r ∘ c) =
      (integral x c).map (fun v => (v:ℂ)) * diagonal d := by
    ext i k
    rw [colored_entry,mul_diagonal,map_apply]
    exact mul_comm _ _
  rw [h,det_mul,det_diagonal,Int.cast_det,mul_comm,show ∏ k, d k = factor r^((n+2)/2) from
    scale_prod r (n+1)]

def pref (m : ℕ) : ℂ := (-3:ℂ)^(m/2) * if Even m then 1 else 3
def winding (m : ℕ) (u : Colour) : ℤ := if Even m then symmW u else skew u
lemma paired_phase (u : Colour) (m : ℕ) :
    phase (-u)*factor false^m+phase u*factor true^m=pref m*(winding m u : ℂ) := by
  have f : factor false=scale := rfl
  have t : factor true= -scale := rfl
  rw [f,t]
  by_cases h : Even m
  · have hs : scale^m = (-3:ℂ)^(m/2) := by
      obtain ⟨k,rfl⟩ := h
      rw [show (k+k)/2=k by omega,← scale_sq,← pow_mul,two_mul]
    rw [h.neg_pow,hs,pref,winding,if_pos h,if_pos h,← phase_plus]
    ring
  · have ho := Nat.not_even_iff_odd.mp h
    have hs : scale^m = (-3:ℂ)^(m/2)*scale := by
      obtain ⟨k,rfl⟩ := ho
      rw [show (2*k+1)/2=k by omega,pow_succ,pow_mul,scale_sq]
    rw [ho.neg_pow,hs,pref,winding,if_neg h,if_neg h]
    calc
      _ = -(phase u-phase (-u))*((-3:ℂ)^(m/2)*scale) := by ring
      _ = -scale^2*((-3:ℂ)^(m/2))*(skew u : ℂ) := by rw [phase_minus];ring
      _ = _ := by rw [scale_sq];ring
end

section
variable {n : ℕ}
def intWeight (m : ℕ) (c : N n → Colour) := ∑ i, winding m (c i)
lemma paired_weight (c : N n → Colour) (m : ℕ) :
    weight c * factor false ^ m + weight (-c) * factor true ^ m =
      pref m * (intWeight m c : ℂ) := by
  simp only [weight,intWeight,Pi.neg_apply,neg_neg,Int.cast_sum,
    Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => paired_phase (c i) m

def W (x : N n → ℤ) (c : N n → Colour) := weight c * (colored (powers x) c).det
lemma paired_det (x : N n → ℤ) (c : N n → Colour) :
    W x c + W x (-c) =
    pref ((n+2)/2) * (((intWeight ((n+2)/2) c * (integral x c).det : ℤ)) : ℂ) := by
  have a : flipVal false ∘ c = c := rfl
  have b : flipVal true ∘ c = -c := rfl
  have p := colored_det x c false
  have q := colored_det x c true
  rw [a] at p
  rw [b] at q
  rw [W,W,p,q,← mul_assoc,← mul_assoc (weight (-c)),← add_mul,paired_weight,
    Int.cast_mul,mul_assoc]


/-- Pair opposite colourings before summing the integer determinants. -/
theorem combine (x : N n → ℤ) :
    2 * ∑ c, W x c =
    pref ((n+2)/2) * (((∑ c, intWeight ((n+2)/2) c * (integral x c).det) : ℤ) : ℂ) := by
  have neg := Equiv.sum_comp (Equiv.neg (N n → Colour)) (W x)
  rw [two_mul]
  conv_lhs => rhs; rw [← neg]
  rw [← sum_add_distrib,Int.cast_sum,Finset.mul_sum]
  exact sum_congr rfl fun c _ => paired_det x c
end

section
open OMA.S_mo_385398
variable {n : ℕ}
def evaluate (x : N n → ℤ) := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun i => (x i : ℂ))
lemma entry_eval (x : N n → ℤ) (σ : Perm (N n)) (k : N n) :
    evaluate x (diffs (n+1) σ k) =
    ((energy x (prev σ k,some (σ k)) : ℤ) : ℂ) := by
  by_cases hk : k.val=0 <;> simp [evaluate,OMA.S_mo_385398.diffs,prev,energy,val,hk]

lemma eval_path (x : N n → ℤ) (σ : Perm (N n)) :
    evaluate x (Matrix.vandermonde (diffs (n+1) σ)).det =
    (matrixOfPath (powers x) σ).det := by
  rw [RingHom.map_det]
  congr 1
  ext i k
  change evaluate x (Matrix.vandermonde (diffs (n+1) σ) i k) = _
  rw [Matrix.vandermonde_apply,map_pow,entry_eval]
  rfl

theorem weighted_D (x : N n → ℤ) :
    ∑ c, weight c * (colored (powers x) c).det =
      (3:ℂ)^(n+1) * evaluate x (D (n+1)) := by
  rw [path_formula,D,map_sum]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [map_mul,map_intCast,eval_path]
  rfl
end

theorem prove_all : OMA.R_mo_385398_R2.H1 := by
  intro n x
  have e := combine (n:=n) x
  unfold W at e
  rw [weighted_D,← mul_assoc] at e
  exact e

end
end VPath

namespace Mo385398CutExpand
open Finset MvPolynomial OMA.S_mo_385398

private theorem exponents_are_perm {n : ℕ} (s : Fin n → ℕ)
    (hinj : Function.Injective s)
    (hsum : (∑ i : Fin n, s i) ≤ ∑ i : Fin n, (i : ℕ)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, s i = (σ i : ℕ) := by
  classical
  let values : Finset ℕ := Finset.univ.image s
  have hcard : values.card = n := by
    simp [values, Finset.card_image_of_injective _ hinj]
  let sorted := values.orderEmbOfFin hcard
  have lower : ∀ k (hk : k < n), k ≤ sorted ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have hs : sorted ⟨k, hkn⟩ < sorted ⟨k+1, hk⟩ :=
        sorted.strictMono (by exact Nat.lt_succ_self k)
      have hi := ih hkn
      omega
  have hsorted_sum : (∑ i : Fin n, sorted i) = ∑ i : Fin n, s i := by
    have h₁ : (∑ i : Fin n, sorted i) = ∑ v ∈ values, v := by
      have hi := Finset.sum_image (f := id) (s := (Finset.univ : Finset (Fin n)))
        (g := (sorted : Fin n → ℕ)) sorted.injective.injOn
      rw [Finset.image_orderEmbOfFin_univ] at hi
      exact hi.symm
    exact h₁.trans (Finset.sum_image hinj.injOn)
  have hsorted (i : Fin n) : sorted i = (i : ℕ) := by
    by_contra hne
    have hlt : (∑ j : Fin n, (j : ℕ)) < ∑ j : Fin n, sorted j :=
      Finset.sum_lt_sum (fun j _ => lower j j.isLt)
        ⟨i, Finset.mem_univ _, by
          have hi := lower i i.isLt
          change (i : ℕ) ≤ sorted i at hi
          omega⟩
    rw [hsorted_sum] at hlt
    omega
  have hbound (i : Fin n) : s i < n := by
    have hm : s i ∈ values := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let j := (values.orderIsoOfFin hcard).symm ⟨s i, hm⟩
    have hj : sorted j = s i := by
      change ((values.orderIsoOfFin hcard) j : ℕ) = s i
      exact congrArg Subtype.val ((values.orderIsoOfFin hcard).apply_symm_apply ⟨s i, hm⟩)
    rw [← hj, hsorted]
    exact j.isLt
  let f : Fin n → Fin n := fun i => ⟨s i, hbound i⟩
  have hf : Function.Injective f := fun i j h => hinj (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩


-- Source: https://github.com/ihor-sokoliuk/open-math-agents/blob/c18b5d6cfb93abd859c0802f9171d0edb73bd2e2/reductions/mo-385398.R1.H2.R1.lean
-- Credit: ihor-sokoliuk for the binomial expansion and suffix balance proof.
-- Here both parity classes are covered and the permutation weights are completely local.
set_option maxHeartbeats 2000000 in
theorem expanded (n : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hw : ∀ u v a b, W u v a b =
      if v ≤ u ∧ u-v ≤ a ∧ a ≤ b+(u-v) then (-1 : ℤ)^(u-v) * a.choose (u-v) else 0) :
    D (n+1) =
      ((∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) *
        ∑ q : Equiv.Perm (Fin (n+1)), (q.sign : ℤ) *
          ∏ i : Fin (n+1), W (∑ j ∈ Ici i, (p j : ℕ)) (∑ j ∈ Ici i, (q j : ℕ))
            (p i) (q i) : ℤ) : MvPolynomial (Fin (n+1)) ℚ) *
        (Matrix.vandermonde (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) ℚ))).det := by
  classical
  let prev {R : Type} [Zero R] (x : Fin (n+1) → R) : Fin (n+1) → R :=
    Fin.cons (α := fun _ => R) 0 (fun i : Fin n => x i.castSucc)

  let nextH (h : Fin (n+1) → ℕ) : Fin (n+1) → ℕ :=
    Fin.snoc (α := fun _ => ℕ) (fun i : Fin n => h i.succ) 0

  let exps (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) (i : Fin (n+1)) : ℕ :=
    ((p i : ℕ) - h i) + nextH h i

  let choices (p : Equiv.Perm (Fin (n+1))) : Finset (Fin (n+1) → ℕ) :=
    Fintype.piFinset fun i => range ((p i : ℕ) + 1)

  let wt (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) : ℤ :=
    (0 : ℤ) ^ h 0 * ∏ i, (-1 : ℤ) ^ h i * ((p i : ℕ).choose (h i) : ℤ)

  let score {d : ℕ} (s : Fin d → ℕ) : ℤ :=
    ∑ q : Equiv.Perm (Fin d), if ∀ i, s i = (q i : ℕ) then (q.sign : ℤ) else 0

  let coeffSum : ℤ :=
    ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) * ∑ h ∈ choices p, wt p h * score (exps p h)

  have prev_prod {R : Type} [CommRing R] (x : Fin (n+1) → R) (h : Fin (n+1) → ℕ) :
      (∏ i, prev x i ^ h i) = (0 : R) ^ h 0 * ∏ i, x i ^ nextH h i := by
    rw [Fin.prod_univ_succ (fun i => prev x i ^ h i),
        Fin.prod_univ_castSucc (fun i => x i ^ nextH h i)]
    simp [prev, nextH]

  have expand {R : Type} [CommRing R] (x : Fin (n+1) → R) (p : Equiv.Perm (Fin (n+1))) :
      (∏ i, (x i - prev x i) ^ (p i : ℕ)) =
      ∑ h ∈ choices p, (wt p h : R) * ∏ i, x i ^ exps p h i := by
    have term (i : Fin (n+1)) : (x i - prev x i) ^ (p i : ℕ) =
        ∑ j ∈ range ((p i : ℕ) + 1), ((-1 : R) ^ j * ((p i : ℕ).choose j : R)) *
          (prev x i ^ j * x i ^ ((p i : ℕ) - j)) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      apply sum_congr rfl
      intro j _
      rw [neg_pow]
      ring
    simp_rw [term]
    unfold choices
    rw [prod_univ_sum]
    apply sum_congr rfl
    intro h _
    simp only [prod_mul_distrib, prev_prod, wt, exps, pow_add]
    push_cast
    ring

  have exps_sum (p : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ) (hh : h ∈ choices p) :
      (∑ i, exps p h i) ≤ ∑ i : Fin (n+1), (i : ℕ) := by
    have hle : ∀ i, h i ≤ (p i : ℕ) := by
      simpa only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] using hh
    have hn : (∑ i, nextH h i) ≤ ∑ i, h i := by
      rw [Fin.sum_univ_castSucc (nextH h), Fin.sum_univ_succ h]
      simp [nextH]
    simp only [exps, sum_add_distrib]
    refine (Nat.add_le_add_left hn _).trans ?_
    rw [← sum_add_distrib]
    simp_rw [Nat.sub_add_cancel (hle _)]
    exact (Equiv.sum_comp p (fun i : Fin (n+1) => (i : ℕ))).le

  have alt_powers {d : ℕ} (s : Fin d → ℕ)
      (hs : (∑ i, s i) ≤ ∑ i : Fin d, (i : ℕ)) :
      (∑ σ : Equiv.Perm (Fin d), (σ.sign : ℤ) * ∏ i, (X (σ i) : MvPolynomial (Fin d) ℚ) ^ s i) =
        (score s : MvPolynomial (Fin d) ℚ) * (Matrix.vandermonde (fun i : Fin d => (X i : MvPolynomial (Fin d) ℚ))).det := by
    have hdet : (∑ σ : Equiv.Perm (Fin d), (σ.sign : ℤ) * ∏ i, (X (σ i) : MvPolynomial (Fin d) ℚ) ^ s i) =
        (Matrix.of fun i j : Fin d => (X i : MvPolynomial (Fin d) ℚ) ^ s j).det := by
      simp [Matrix.det_apply']
    rw [hdet]
    by_cases hinj : Function.Injective s
    · obtain ⟨q, hq⟩ := exponents_are_perm s hinj hs
      have hscore : score s = (q.sign : ℤ) := by
        unfold score
        rw [sum_eq_single q]
        · simp [hq]
        · intro r _ hne
          apply if_neg
          intro hr
          apply hne
          exact Equiv.ext fun i => Fin.ext ((hr i).symm.trans (hq i))
        · simp
      have hm : (Matrix.of fun i j : Fin d => (X i : MvPolynomial (Fin d) ℚ) ^ s j) =
          (Matrix.vandermonde (fun i : Fin d => (X i : MvPolynomial (Fin d) ℚ))).submatrix id q := by
        ext i j
        simp [Matrix.vandermonde_apply, hq]
      rw [hscore, hm, Matrix.det_permute']
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin d, s i = s j ∧ i ≠ j := by
        by_contra! hc
        exact hinj (fun _ _ h => hc _ _ h)
      have hscore : score s = 0 := by
        apply sum_eq_zero
        intro q _
        apply if_neg
        intro hq
        exact hne (q.injective (Fin.ext ((hq i).symm.trans (hij.trans (hq j)))))
      rw [hscore, Int.cast_zero, zero_mul]
      exact Matrix.det_zero_of_column_eq hne (by intro l; simp [hij])

  let xx (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℚ := X (σ i)

  have diffs_prev (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
      diffs (n+1) σ i = xx σ i - prev (xx σ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [OMA.S_mo_385398.diffs, xx, prev]
    · simp [OMA.S_mo_385398.diffs, xx, prev]
      rfl

  have det_coeff (σ : Equiv.Perm (Fin (n+1))) :
      (Matrix.vandermonde (diffs (n+1) σ)).det =
      ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) *
        ∑ h ∈ choices p, (wt p h : MvPolynomial (Fin (n+1)) ℚ) * ∏ i, xx σ i ^ exps p h i := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply sum_congr rfl
    intro p _
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, diffs_prev, expand]

  have D_coeff : D (n+1) =
      (coeffSum : MvPolynomial (Fin (n+1)) ℚ) * (Matrix.vandermonde (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) ℚ))).det := by
    unfold D coeffSum
    simp_rw [det_coeff, Finset.mul_sum]
    push_cast
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro h hh
    rw [mul_assoc, mul_assoc, ← alt_powers _ (exps_sum p h hh), Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    unfold xx
    ring


  have forced (p q : Equiv.Perm (Fin (n+1))) (h : Fin (n+1) → ℕ)
      (hh : h ∈ choices p) (hq : ∀ i, exps p h i = (q i : ℕ)) :
      ∀ i, h i + (∑ j ∈ Ici i, (q j : ℕ)) = ∑ j ∈ Ici i, (p j : ℕ) := by
    have hle : ∀ i, h i ≤ (p i : ℕ) := by
      simpa only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] using hh
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      have hl : Ici (Fin.last n) = {Fin.last n} := by
        ext j
        rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
        omega
      rw [hl, sum_singleton, sum_singleton, ← hq]
      simp only [exps, nextH, Fin.snoc_last, add_zero]
      exact Nat.add_sub_of_le (hle _)
    | cast i ih =>
      have hs : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
        ext j
        rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega
      have hn : i.castSucc ∉ Ici i.succ := by rw [mem_Ici, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
      rw [hs, sum_insert hn, sum_insert hn, ← hq i.castSucc]
      simp only [exps, nextH, Fin.snoc_castSucc]
      rw [← add_assoc, ← add_assoc, Nat.add_sub_of_le (hle i.castSucc), add_assoc, ih]
  suffices coeffSum = ∑ p : Equiv.Perm (Fin (n+1)), (p.sign : ℤ) *
      ∑ q : Equiv.Perm (Fin (n+1)), (q.sign : ℤ) *
        ∏ i : Fin (n+1), W (∑ j ∈ Ici i, (p j : ℕ)) (∑ j ∈ Ici i, (q j : ℕ)) (p i) (q i) by
    rw [D_coeff, this]
  unfold coeffSum score
  simp_rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  let u (i : Fin (n+1)) := ∑ j ∈ Ici i, (p j : ℕ)
  let v (i : Fin (n+1)) := ∑ j ∈ Ici i, (q j : ℕ)
  let t (i : Fin (n+1)) := u i - v i
  let good (i : Fin (n+1)) := v i ≤ u i ∧ t i ≤ (p i : ℕ) ∧ (p i : ℕ) ≤ (q i : ℕ) + t i
  have wt0 : t 0 = 0 := by
    have hi : Ici (0 : Fin (n+1)) = univ := by ext j; simp
    unfold t u v
    rw [hi, Equiv.sum_comp p Fin.val, Equiv.sum_comp q Fin.val, Nat.sub_self]
  have needed (h : Fin (n+1) → ℕ) (hh : h ∈ choices p)
      (hq : ∀ i, exps p h i = (q i : ℕ)) : h = t ∧ ∀ i, good i := by
    have he : ∀ i, h i + v i = u i := forced p q h hh hq
    have eh : h = t := by funext i; unfold t; rw [← he, Nat.add_sub_cancel]
    have hle : ∀ i, h i ≤ (p i : ℕ) := by
      simpa only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] using hh
    refine ⟨eh, fun i => ?_⟩
    have hi := he i
    have heq := hq i
    unfold exps at heq
    unfold good
    rw [← eh]
    have := hle i
    omega
  by_cases hg : ∀ i, good i
  · have ht : t ∈ choices p := by
      simp only [choices, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
      exact fun i => (hg i).2.1
    have he : ∀ i, exps p t i = (q i : ℕ) := by
      intro i
      have eg : t i + v i = u i := Nat.sub_add_cancel (hg i).1
      have hle := (hg i).2.1
      have e' : nextH t i + (p i : ℕ) = t i + (q i : ℕ) := by
        cases i using Fin.lastCases with
        | last =>
          have ht' : Ici (Fin.last n) = {Fin.last n} := by
            ext j
            rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
            omega
          simp only [u,v,ht',sum_singleton] at eg
          simp only [nextH, Fin.snoc_last]
          omega
        | cast i =>
          have hi : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
            ext j
            rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def,
              Fin.val_castSucc, Fin.val_succ]
            omega
          have hn : i.castSucc ∉ Ici i.succ := by simp
          have ei : t i.succ + v i.succ = u i.succ := Nat.sub_add_cancel (hg i.succ).1
          simp only [u,v,hi,sum_insert hn] at eg ei
          simp only [nextH, Fin.snoc_castSucc]
          omega
      unfold exps
      omega
    rw [sum_eq_single_of_mem t ht, if_pos he]
    · have ew (i : Fin (n+1)) : W (u i) (v i) (p i) (q i) =
          (-1 : ℤ)^t i * (p i : ℕ).choose (t i) := by rw [hw, if_pos (hg i)]
      unfold wt
      rw [wt0, pow_zero, one_mul]
      change _ = (p.sign : ℤ) * ((q.sign : ℤ) * ∏ i, W (u i) (v i) (p i) (q i))
      simp_rw [ew]
      ring
    · intro h hh hne
      rw [if_neg (fun hq => hne (needed h hh hq).1)]
      simp
  · obtain ⟨i,hi⟩ := not_forall.mp hg
    have hwz : W (u i) (v i) (p i) (q i) = 0 := by rw [hw, if_neg hi]
    rw [prod_eq_zero (mem_univ i) hwz, mul_zero, mul_zero]
    refine sum_eq_zero fun h hh => ?_
    rw [if_neg (fun hq => hi ((needed h hh hq).2 i))]
    simp

open Finset MvPolynomial OMA.S_mo_385398

private lemma prod_Iio_sub (j : ℕ) :
    (∏ i : Fin j, ((j : ℂ) - (i.val : ℂ))) = (j.factorial : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hsub : ∀ i : Fin j, (↑j + (1 : ℂ) - (↑i.val + 1)) = (↑j - ↑i.val) := fun i => by ring
    simp_rw [hsub]
    rw [ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private lemma vandermonde_eval_consec (n : ℕ) :
    MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun i : Fin (n+1) => ((i.val + 1 : ℤ) : ℂ))
      (Matrix.vandermonde (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) ℚ))).det =
    ((∏ i : Fin (n+1), (i.val.factorial : ℤ)) : ℂ) := by
  rw [RingHom.map_det]
  have hmat : ((MvPolynomial.eval₂Hom (algebraMap ℚ ℂ)
      (fun i : Fin (n+1) => ((i.val + 1 : ℤ) : ℂ))).mapMatrix
      (Matrix.vandermonde (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) ℚ)))) =
      Matrix.vandermonde (fun i : Fin (n+1) => ((i.val + 1 : ℤ) : ℂ)) := by
    ext i k
    simp [Matrix.vandermonde_apply]
  rw [hmat, Matrix.det_vandermonde]
  push_cast
  have hfac : ∀ j : Fin (n+1),
      (∏ i ∈ Finset.Ioi j, ((((i.val : ℂ) + 1) - ((j.val : ℂ) + 1)))) =
      ∏ i ∈ Finset.Ioi j, ((i.val : ℂ) - (j.val : ℂ)) := fun j =>
    Finset.prod_congr rfl fun i _ => by ring
  -- Reindex ∏_{j < i} (i - j) as ∏_{i} ∏_{j < i} (i - j)
  have hswap : (∏ j : Fin (n+1), ∏ i ∈ Finset.Ioi j, (((i.val : ℂ) + 1) - ((j.val : ℂ) + 1))) =
      ∏ i : Fin (n+1), ∏ j ∈ Finset.Iio i, ((i.val : ℂ) - (j.val : ℂ)) := by
    simp_rw [hfac]
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hq
      exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
    · intro _ _; rfl
  rw [hswap]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hIio : (∏ j ∈ Finset.Iio i, ((i.val : ℂ) - (j.val : ℂ))) =
      ∏ j : Fin i.val, ((i.val : ℂ) - (j.val : ℂ)) := by
    refine Finset.prod_bij (fun j hj => ⟨j.val, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin i.val → ℕ) h)
    · intro k _
      exact ⟨⟨k.val, k.isLt.trans i.isLt⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr k.isLt), rfl⟩
    · intro _ _; rfl
  rw [hIio, prod_Iio_sub]

theorem full_cut_identity (n : ℕ) :
    let V := Fin (n+1)
    let P := Equiv.Perm V
    let h (a b : P) (i : V) := (∑ j ∈ Ici i, (a j).val) - ∑ j ∈ Ici i, (b j).val
    let ok (a b : P) := ∀ i, (∑ j ∈ Ici i, (b j).val) ≤ (∑ j ∈ Ici i, (a j).val) ∧
      h a b i ≤ (a i).val ∧ (a i).val ≤ (b i).val + h a b i
    let W (a b : P) := ∏ i, (a i).val.choose (h a b i)
    let S (a b : P) := (a.sign : ℤ) * (b.sign : ℤ) * (-1 : ℤ)^(∑ i, h a b i)
    let x (i : V) : ℤ := i.val + 1
    let m := (n+2)/2
    let s (d : ZMod 3) : ℤ := if d = 0 then 0 else if d = 1 then 1 else -1
    let b (d : ZMod 3) : ℤ := if d = 0 then 2 else -1
    let A (c : V → ZMod 3) : Matrix V V ℤ := Matrix.of fun i k =>
      ∑ u : Option V, (if Even k.val then s (c i - u.elim 0 c) else b (c i - u.elim 0 c)) *
        (x i - u.elim 0 x)^k.val
    let w (c : V → ZMod 3) : ℤ := ∑ i, if Even m then b (c i) else s (c i)
    (-3:ℤ)^(m/2) * (if Even m then 1 else 3) * (∑ c, w c * (A c).det) =
      2 * 3^(n+1) * (∏ i : V, (i.val.factorial : ℤ)) *
        (∑ a : P, ∑ b : P, if ok a b then S a b * (W a b : ℤ) else 0) := by
  classical
  intro V P h ok W S x m s b A w
  have hr2 := VPath.prove_all n x
  dsimp only at hr2
  let Wf : ℕ → ℕ → ℕ → ℕ → ℤ := fun u v a0 b0 =>
    if v ≤ u ∧ u - v ≤ a0 ∧ a0 ≤ b0 + (u - v) then (-1 : ℤ)^(u - v) * a0.choose (u - v) else 0
  have hexp := expanded n Wf (fun _ _ _ _ => rfl)
  have heval := congrArg (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun i : V => (x i : ℂ))) hexp
  rw [map_mul, map_intCast, vandermonde_eval_consec n] at heval
  have hsum_eq :
      (∑ p : P, (p.sign : ℤ) *
        ∑ q : P, (q.sign : ℤ) *
          ∏ i : V, Wf (∑ j ∈ Ici i, (p j : ℕ)) (∑ j ∈ Ici i, (q j : ℕ)) (p i) (q i)) =
      ∑ a : P, ∑ b : P, if ok a b then S a b * (W a b : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hok : ok a b
    · rw [if_pos hok]
      have hprod : (∏ i : V, Wf (∑ j ∈ Ici i, (a j : ℕ)) (∑ j ∈ Ici i, (b j : ℕ)) (a i) (b i)) =
          (-1 : ℤ)^(∑ i : V, h a b i) * (W a b : ℤ) := by
        have hterm (i : V) :
            Wf (∑ j ∈ Ici i, (a j : ℕ)) (∑ j ∈ Ici i, (b j : ℕ)) (a i) (b i) =
            (-1 : ℤ)^(h a b i) * ((a i).val.choose (h a b i) : ℤ) := by
          unfold Wf
          exact if_pos (hok i)
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        unfold W
        rw [Nat.cast_prod]
      rw [hprod]
      unfold S
      ring
    · rw [if_neg hok]
      obtain ⟨i, hi⟩ := not_forall.mp hok
      have hz : Wf (∑ j ∈ Ici i, (a j : ℕ)) (∑ j ∈ Ici i, (b j : ℕ)) (a i) (b i) = 0 := by
        unfold Wf; exact if_neg hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero, mul_zero]
  rw [hsum_eq] at heval
  rw [heval] at hr2
  have hcast :
      (((-3:ℤ)^(m/2) * (if Even m then 1 else 3) * (∑ c, w c * (A c).det) : ℤ) : ℂ) =
      (((2 * 3^(n+1) * (∏ i : V, (i.val.factorial : ℤ)) *
        (∑ a : P, ∑ b : P, if ok a b then S a b * (W a b : ℤ) else 0)) : ℤ) : ℂ) := by
    have hlhs :
        (((-3:ℤ)^(m/2) * (if Even m then 1 else 3) * (∑ c, w c * (A c).det) : ℤ) : ℂ) =
        (-3:ℂ)^(m/2) * (if Even m then 1 else 3) * (((∑ c, w c * (A c).det) : ℤ) : ℂ) := by
      split_ifs <;> push_cast <;> ring
    have hrhs :
        (((2 * 3^(n+1) * (∏ i : V, (i.val.factorial : ℤ)) *
          (∑ a : P, ∑ b : P, if ok a b then S a b * (W a b : ℤ) else 0)) : ℤ) : ℂ) =
        (2 * 3^(n+1) : ℂ) *
          ((((∑ a : P, ∑ b : P, if ok a b then S a b * (W a b : ℤ) else 0) : ℤ) : ℂ) *
            (((∏ i : V, (i.val.factorial : ℤ)) : ℤ) : ℂ)) := by
      push_cast; ring
    have hprod_cast : (((∏ i : V, (i.val.factorial : ℤ)) : ℤ) : ℂ) =
        ∏ i : V, ((i.val.factorial : ℕ) : ℂ) := by
      rw [Int.cast_prod]; simp
    rw [hlhs, hrhs, hprod_cast]
    exact hr2.symm
  exact Int.cast_injective hcast

end Mo385398CutExpand


namespace Mo385398OddPP
open Finset Equiv
open scoped Classical



-- Section C1: Prime-power binomial characterization

lemma padicValNat_choose_le_log {p L c : ℕ} (hp : p.Prime) (hL : 0 < L) (hc : c ≤ L) :
    padicValNat p (L.choose c) ≤ Nat.log p L := by
  have : Fact p.Prime := ⟨hp⟩
  let b := Nat.log p L + 1
  have hLb : Nat.log p L < b := Nat.lt_succ_self _
  have hcb : Nat.log p c < b := lt_of_le_of_lt (Nat.log_mono_right hc) hLb
  have hsubb : Nat.log p (L - c) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le L c)) hLb
  have hmul : L.choose c * c.factorial * (L - c).factorial = L.factorial :=
    Nat.choose_mul_factorial_mul_factorial hc
  have hch_ne : L.choose c ≠ 0 := (Nat.choose_pos hc).ne'
  have hcf_ne : c.factorial ≠ 0 := Nat.factorial_ne_zero c
  have hsf_ne : (L - c).factorial ≠ 0 := Nat.factorial_ne_zero (L - c)
  have hval : padicValNat p (L.choose c) + padicValNat p c.factorial +
      padicValNat p (L - c).factorial = padicValNat p L.factorial := by
    have h1 := congrArg (padicValNat p) hmul
    rw [padicValNat.mul (mul_ne_zero hch_ne hcf_ne) hsf_ne,
        padicValNat.mul hch_ne hcf_ne] at h1
    exact h1
  rw [padicValNat_factorial hLb, padicValNat_factorial hcb, padicValNat_factorial hsubb] at hval
  have hterm : ∀ i ∈ Ico 1 b, L / p ^ i ≤ c / p ^ i + (L - c) / p ^ i + 1 := by
    intro i _
    have hd : 0 < p ^ i := pow_pos hp.pos i
    have h1 := Nat.div_add_mod c (p ^ i)
    have h2 := Nat.div_add_mod (L - c) (p ^ i)
    have hm1 := Nat.mod_lt c hd
    have hm2 := Nat.mod_lt (L - c) hd
    have hadd : c + (L - c) = L := Nat.add_sub_of_le hc
    have hlt : L < (c / p ^ i + (L - c) / p ^ i + 2) * p ^ i := by nlinarith
    have hdiv : L / p ^ i < c / p ^ i + (L - c) / p ^ i + 2 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
    omega
  have hsum : (∑ i ∈ Ico 1 b, L / p ^ i) ≤
      (∑ i ∈ Ico 1 b, c / p ^ i) + (∑ i ∈ Ico 1 b, (L - c) / p ^ i) + (Ico 1 b).card := by
    calc (∑ i ∈ Ico 1 b, L / p ^ i)
        ≤ ∑ i ∈ Ico 1 b, (c / p ^ i + (L - c) / p ^ i + 1) := Finset.sum_le_sum hterm
      _ = (∑ i ∈ Ico 1 b, c / p ^ i) + (∑ i ∈ Ico 1 b, (L - c) / p ^ i) + (Ico 1 b).card := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (Ico 1 b).card = Nat.log p L := by
    rw [Nat.card_Ico]
    exact Nat.add_sub_cancel _ 1
  omega

lemma prime_pow_padicVal_choose_le {p L c : ℕ} (hp : p.Prime) (hL : 0 < L) (hc : c ≤ L) :
    p ^ padicValNat p (L.choose c) ≤ L :=
  (Nat.pow_le_pow_right hp.pos (padicValNat_choose_le_log hp hL hc)).trans
    (Nat.pow_log_le_self p hL.ne')

lemma choose_two_le_choose {L c : ℕ} (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ L) :
    L.choose 2 ≤ L.choose c := by
  suffices half : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ L → L.choose 2 ≤ L.choose k by
    by_cases h : 2 * c ≤ L
    · exact half c hc1 h
    · rw [← Nat.choose_symm (by omega : c ≤ L)]
      exact half (L - c) (by omega) (by omega)
  intro k hk1 hk2
  induction k, hk1 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep := Nat.choose_succ_right_eq L k
    have hle : L.choose k ≤ L.choose (k + 1) := by
      have : L.choose k * (k + 1) ≤ L.choose (k + 1) * (k + 1) := by
        calc L.choose k * (k + 1) ≤ L.choose k * (L - k) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = L.choose (k + 1) * (k + 1) := hstep.symm
      exact Nat.le_of_mul_le_mul_right this (by omega)
    exact (ih (by omega)).trans hle

lemma choose_gt_of_interior {L c : ℕ} (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ L) : L < L.choose c := by
  have h2 : L < L.choose 2 := by
    rw [Nat.choose_two_right]
    have h4 : 4 ≤ L := by omega
    have : 2 * L + 2 ≤ L * (L - 1) := by
      have : 3 ≤ L - 1 := by omega
      nlinarith
    omega
  exact h2.trans_le (choose_two_le_choose hc1 hc2)

lemma primePow_dvd_choose_imp {p k L c : ℕ} (hp : p.Prime)
    (hc0 : 0 < c) (hcL : c < L) (hdvd : L.choose c ∣ p ^ k) :
    (c = 1 ∨ c = L - 1) ∧ L.choose c = L ∧ ∃ e : ℕ, 1 ≤ e ∧ L = p ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, _, heq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hle : L.choose c ≤ L := by
    have hv : padicValNat p (L.choose c) = e := by
      rw [heq, padicValNat.prime_pow]
    have hpow := prime_pow_padicVal_choose_le hp (by omega) hcL.le
    rwa [hv, ← heq] at hpow
  have hnotint : ¬ (2 ≤ c ∧ c + 2 ≤ L) := fun ⟨h1, h2⟩ =>
    (choose_gt_of_interior h1 h2).not_ge hle
  have hcases : c = 1 ∨ c = L - 1 := by omega
  have hch : L.choose c = L := by
    rcases hcases with rfl | rfl
    · exact Nat.choose_one_right L
    · rw [← Nat.choose_symm (by omega : L - 1 ≤ L), show L - (L - 1) = 1 by omega,
          Nat.choose_one_right]
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at heq
    omega
  exact ⟨hcases, hch, e, he1, hch.symm.trans heq⟩

-- Section C2: Inversion count on List ℕ and Equiv.Perm.sign

def invCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (y < x)) + invCount xs

def crossInv : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | x :: xs, l₂ => l₂.countP (fun y => decide (y < x)) + crossInv xs l₂

lemma invCount_append (l₁ l₂ : List ℕ) :
    invCount (l₁ ++ l₂) = invCount l₁ + invCount l₂ + crossInv l₁ l₂ := by
  induction l₁ with
  | nil => simp [invCount, crossInv]
  | cons x xs ih =>
    simp only [List.cons_append, invCount, crossInv, List.countP_append, ih]
    omega

lemma crossInv_append_right (l₁ l₂ l₃ : List ℕ) :
    crossInv l₁ (l₂ ++ l₃) = crossInv l₁ l₂ + crossInv l₁ l₃ := by
  induction l₁ with
  | nil => simp [crossInv]
  | cons x xs ih =>
    simp only [crossInv, List.countP_append, ih]
    omega

lemma crossInv_append_left (l₁ l₂ l₃ : List ℕ) :
    crossInv (l₁ ++ l₂) l₃ = crossInv l₁ l₃ + crossInv l₂ l₃ := by
  induction l₁ with
  | nil => simp [crossInv]
  | cons x xs ih =>
    simp only [List.cons_append, crossInv, ih]
    omega

lemma countP_lt_add_gt {x : ℕ} {l : List ℕ} (hx : x ∉ l) :
    l.countP (fun y => decide (y < x)) + l.countP (fun y => decide (x < y)) = l.length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hne : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    have hih := ih hxs
    simp only [List.countP_cons, List.length_cons]
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.not_gt] <;> omega

lemma crossInv_singleton_right (l : List ℕ) (y : ℕ) :
    crossInv l [y] = l.countP (fun x => decide (y < x)) := by
  induction l with
  | nil => simp [crossInv]
  | cons x xs ih =>
    simp only [crossInv, List.countP_cons, List.countP_nil, ih]
    by_cases h : y < x
    · simp [h, add_comm]
    · simp [h]

lemma crossInv_nil_right (l : List ℕ) : crossInv l [] = 0 := by
  induction l with
  | nil => simp [crossInv]
  | cons _ _ ih => simp [crossInv, ih]

lemma crossInv_add_swap {l₁ l₂ : List ℕ} (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    crossInv l₁ l₂ + crossInv l₂ l₁ = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [crossInv, crossInv_nil_right]
  | cons x xs ih =>
    have hx : x ∉ l₂ := hdisj x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∉ l₂ := fun y hy => hdisj y (List.mem_cons_of_mem x hy)
    have hih := ih hxs
    have h1 : crossInv l₂ (x :: xs) = crossInv l₂ [x] + crossInv l₂ xs := by
      simpa using crossInv_append_right l₂ [x] xs
    rw [h1, crossInv_singleton_right]
    simp only [crossInv, List.length_cons]
    have hsum := countP_lt_add_gt hx
    have hmul : (xs.length + 1) * l₂.length = xs.length * l₂.length + l₂.length := by ring
    omega

lemma invCount_reverse {l : List ℕ} (hnd : l.Nodup) :
    invCount l.reverse + invCount l = l.length.choose 2 := by
  induction l with
  | nil => simp [invCount]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hih := ih hnd.2
    rw [List.reverse_cons, invCount_append, invCount, invCount]
    simp only [invCount, List.countP_nil, add_zero]
    rw [crossInv_singleton_right, List.countP_reverse]
    have hsum := countP_lt_add_gt hnd.1
    rw [List.length_cons]
    have hch : (xs.length + 1).choose 2 = xs.length.choose 2 + xs.length := by
      have h0 : (xs.length + 1).choose (1 + 1) = xs.length.choose 1 + xs.length.choose (1 + 1) :=
        Nat.choose_succ_succ xs.length 1
      rw [Nat.choose_one_right] at h0
      exact h0.trans (Nat.add_comm _ _)
    omega

lemma invCount_swap_blocks {A X M Y B : List ℕ}
    (hXM : ∀ x ∈ X, x ∉ M) (hMY : ∀ m ∈ M, m ∉ Y) (hXY : ∀ x ∈ X, x ∉ Y) :
    (invCount (A ++ Y ++ M ++ X ++ B) : ℤ) - (invCount (A ++ X ++ M ++ Y ++ B) : ℤ) ≡
      ((X.length * M.length + Y.length * M.length + X.length * Y.length : ℕ) : ℤ) [ZMOD 2] := by
  have h1 : invCount (A ++ X ++ M ++ Y ++ B) =
      invCount A + invCount X + invCount M + invCount Y + invCount B +
      crossInv A X + crossInv A M + crossInv A Y + crossInv A B +
      crossInv X M + crossInv X Y + crossInv X B +
      crossInv M Y + crossInv M B + crossInv Y B := by
    simp only [List.append_assoc, invCount_append, crossInv_append_right]
    omega
  have h2 : invCount (A ++ Y ++ M ++ X ++ B) =
      invCount A + invCount Y + invCount M + invCount X + invCount B +
      crossInv A Y + crossInv A M + crossInv A X + crossInv A B +
      crossInv Y M + crossInv Y X + crossInv Y B +
      crossInv M X + crossInv M B + crossInv X B := by
    simp only [List.append_assoc, invCount_append, crossInv_append_right]
    omega
  have sXM := crossInv_add_swap hXM
  have sMY := crossInv_add_swap hMY
  have sXY := crossInv_add_swap hXY
  rw [h1, h2, Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hd : ∃ k : ℤ,
      ((invCount A + invCount Y + invCount M + invCount X + invCount B +
        crossInv A Y + crossInv A M + crossInv A X + crossInv A B +
        crossInv Y M + crossInv Y X + crossInv Y B +
        crossInv M X + crossInv M B + crossInv X B : ℕ) : ℤ) -
      ((invCount A + invCount X + invCount M + invCount Y + invCount B +
        crossInv A X + crossInv A M + crossInv A Y + crossInv A B +
        crossInv X M + crossInv X Y + crossInv X B +
        crossInv M Y + crossInv M B + crossInv Y B : ℕ) : ℤ) -
      ((X.length * M.length + Y.length * M.length + X.length * Y.length : ℕ) : ℤ) = 2 * k := by
    refine ⟨-((crossInv X M : ℤ) + (crossInv M Y : ℤ) + (crossInv X Y : ℤ)), ?_⟩
    push_cast
    linarith [show (crossInv X M : ℤ) + (crossInv M X : ℤ) = (X.length : ℤ) * (M.length : ℤ) by exact_mod_cast sXM,
              show (crossInv M Y : ℤ) + (crossInv Y M : ℤ) = (M.length : ℤ) * (Y.length : ℤ) by exact_mod_cast sMY,
              show (crossInv X Y : ℤ) + (crossInv Y X : ℤ) = (X.length : ℤ) * (Y.length : ℤ) by exact_mod_cast sXY]
  obtain ⟨k, hk⟩ := hd
  rw [hk]
  omega

private lemma fin_invCount_eq {N : ℕ} (f : Fin N → ℕ) :
    invCount (List.ofFn f) =
      ((univ : Finset (Fin N × Fin N)).filter fun q => q.1 < q.2 ∧ f q.2 < f q.1).card := by
  induction N with
  | zero => simp [invCount]
  | succ N ih =>
    rw [List.ofFn_succ, invCount, ih (fun i : Fin N => f i.succ)]
    let S := (univ : Finset (Fin (N + 1) × Fin (N + 1))).filter fun q => q.1 < q.2 ∧ f q.2 < f q.1
    let S0 := S.filter fun q => q.1 = 0
    let S1 := S.filter fun q => q.1 ≠ 0
    have hsplit : S.card = S0.card + S1.card := by
      rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext q
      by_cases hq : q.1 = 0
      · simp [S0, S1, hq]
      · simp [S0, S1, hq]
    have hS0 : S0.card = (List.ofFn fun i : Fin N => f i.succ).countP (fun y => decide (y < f 0)) := by
      have h1 : S0.card = ((univ : Finset (Fin N)).filter fun j => f j.succ < f 0).card := by
        refine Finset.card_bij (fun q hq => q.2.pred (by
          have hqS := (mem_filter.mp hq).1
          have hlt := (mem_filter.mp hqS).2.1
          have hz := (mem_filter.mp hq).2
          intro h0; rw [hz, h0] at hlt; exact lt_irrefl _ hlt)) ?_ ?_ ?_
        · intro q hq
          have hqS := (mem_filter.mp hq).1
          have hlt := (mem_filter.mp hqS).2.1
          have hfl := (mem_filter.mp hqS).2.2
          have hz := (mem_filter.mp hq).2
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          simpa [hz] using hfl
        · intro q₁ hq₁ q₂ hq₂ h
          have hz₁ := (mem_filter.mp hq₁).2
          have hz₂ := (mem_filter.mp hq₂).2
          ext
          · rw [hz₁, hz₂]
          · have := congrArg Fin.succ h
            simpa using congrArg Fin.val this
        · intro j hj
          have hfj := (mem_filter.mp hj).2
          refine ⟨(0, j.succ), ?_, by simp⟩
          simp [S0, S, hfj, Fin.succ_pos]
      rw [h1]
      clear h1 S0 S1 S hsplit ih
      -- relate Finset.filter card to List.ofFn countP
      have hlist : ∀ (M : ℕ) (g : Fin M → ℕ) (a : ℕ),
          ((univ : Finset (Fin M)).filter fun j => g j < a).card =
          (List.ofFn g).countP (fun y => decide (y < a)) := by
        intro M g a
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [List.ofFn_succ, List.countP_cons, ← ihM (fun i => g i.succ)]
          have : ((univ : Finset (Fin (M + 1))).filter fun j => g j < a).card =
              (if g 0 < a then 1 else 0) +
              ((univ : Finset (Fin M)).filter fun j => g j.succ < a).card := by
            rw [Fin.univ_succ, filter_cons]
            have hcm : ((univ.map ⟨Fin.succ, Fin.succ_injective _⟩).filter
                (fun j => g j < a)).card =
                ((univ : Finset (Fin M)).filter fun j => g j.succ < a).card := by
              rw [filter_map, card_map]; rfl
            by_cases h0 : g 0 < a <;> simp [h0, hcm, add_comm]
          rw [this]
          by_cases h0 : g 0 < a <;> simp [h0, add_comm]
      exact hlist N (fun i => f i.succ) (f 0)
    have hS1 : S1.card = ((univ : Finset (Fin N × Fin N)).filter
        fun q => q.1 < q.2 ∧ f q.2.succ < f q.1.succ).card := by
      refine Finset.card_bij (fun q hq =>
        (q.1.pred (mem_filter.mp hq).2,
         q.2.pred (by
           have hlt := (mem_filter.mp (mem_filter.mp hq).1).2.1
           intro h0; rw [h0] at hlt; exact (Fin.not_lt_zero _ hlt)))) ?_ ?_ ?_
      · intro q hq
        have hlt := (mem_filter.mp (mem_filter.mp hq).1).2.1
        have hfl := (mem_filter.mp (mem_filter.mp hq).1).2.2
        have hz := (mem_filter.mp hq).2
        have hz2 : q.2 ≠ 0 := fun h0 => by rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
        rw [mem_filter]
        refine ⟨mem_univ _, ?_, ?_⟩
        · rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact hlt
        · simpa [Fin.succ_pred] using hfl
      · intro q₁ hq₁ q₂ hq₂ h
        have h1 := congrArg (fun p => Fin.succ p.1) h
        have h2 := congrArg (fun p => Fin.succ p.2) h
        simp only [Fin.succ_pred] at h1 h2
        exact Prod.ext h1 h2
      · intro q hq
        have hlt := (mem_filter.mp hq).2.1
        have hfl := (mem_filter.mp hq).2.2
        refine ⟨(q.1.succ, q.2.succ), ?_, by simp⟩
        simp [S1, S, hlt, hfl]
    rw [← hS0, ← hS1, ← hsplit]

lemma perm_sign_eq_invCount {N : ℕ} (p : Equiv.Perm (Fin N)) :
    (p.sign : ℤ) = (-1 : ℤ) ^ invCount (List.ofFn fun i : Fin N => (p i).val) := by
  rw [fin_invCount_eq]
  have hv1 := Matrix.det_vandermonde (fun i : Fin N => (i.val : ℤ))
  have hv2 := Matrix.det_vandermonde (fun i : Fin N => ((p i).val : ℤ))
  have hperm : (Matrix.vandermonde fun i : Fin N => ((p i).val : ℤ)).det =
      (p.sign : ℤ) * (Matrix.vandermonde fun i : Fin N => (i.val : ℤ)).det := by
    have hsub : (Matrix.vandermonde fun i : Fin N => ((p i).val : ℤ)) =
        (Matrix.vandermonde fun i : Fin N => (i.val : ℤ)).submatrix p id := by
      ext i j; simp [Matrix.vandermonde_apply]
    rw [hsub, Matrix.det_permute]; rfl
  rw [hv1, hv2] at hperm
  -- Rewrite products over i, j ∈ Ioi i as products over pairs (i, j) with i < j
  let P := (univ : Finset (Fin N × Fin N)).filter fun q => q.1 < q.2
  have hprod_eq : ∀ g : Fin N → ℤ,
      (∏ i : Fin N, ∏ j ∈ Ioi i, (g j - g i)) = ∏ q ∈ P, (g q.2 - g q.1) := by
    intro g
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
      simp [P, hx]
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · intro q hq
      simp only [P, mem_filter, mem_univ, true_and] at hq
      exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩
    · intro _ _; rfl
  rw [hprod_eq, hprod_eq] at hperm
  -- Each factor in LHS equals (-1)^(if p q.2 < p q.1 then 1 else 0) * |(p q.2 : ℤ) - (p q.1 : ℤ)|
  have hfac : ∀ q ∈ P,
      ((p q.2).val : ℤ) - ((p q.1).val : ℤ) =
      (-1 : ℤ) ^ (if p q.2 < p q.1 then 1 else 0) * |((p q.2).val : ℤ) - ((p q.1).val : ℤ)| := by
    intro q _
    by_cases h : p q.2 < p q.1
    · have hlt : ((p q.2).val : ℤ) < ((p q.1).val : ℤ) := by exact_mod_cast h
      rw [if_pos h, pow_one, abs_of_neg (by omega)]; ring
    · have hle : ((p q.1).val : ℤ) ≤ ((p q.2).val : ℤ) := by
        exact_mod_cast le_of_not_gt h
      rw [if_neg h, pow_zero, one_mul, abs_of_nonneg (by omega)]
  have hlhs : (∏ q ∈ P, (((p q.2).val : ℤ) - ((p q.1).val : ℤ))) =
      (-1 : ℤ) ^ (P.filter fun q => p q.2 < p q.1).card *
      ∏ q ∈ P, |((p q.2).val : ℤ) - ((p q.1).val : ℤ)| := by
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    simp [Finset.sum_boole]
  -- Bijection on P: q ↦ (min (p q.1) (p q.2), max (p q.1) (p q.2)) shows the abs product equals RHS product
  have habs_eq : (∏ q ∈ P, |((p q.2).val : ℤ) - ((p q.1).val : ℤ)|) =
      ∏ q ∈ P, ((q.2.val : ℤ) - (q.1.val : ℤ)) := by
    refine Finset.prod_bij (fun q _ => (min (p q.1) (p q.2), max (p q.1) (p q.2))) ?_ ?_ ?_ ?_
    · intro q hq
      have hlt : q.1 < q.2 := (mem_filter.mp hq).2
      have hne : p q.1 ≠ p q.2 := p.injective.ne hlt.ne
      simp only [P, mem_filter, mem_univ, true_and]
      rcases lt_or_gt_of_ne hne with h | h <;> simp [min_eq_left h.le, max_eq_right h.le,
        min_eq_right h.le, max_eq_left h.le, h]
    · intro q₁ hq₁ q₂ hq₂ h
      have hlt₁ : q₁.1 < q₁.2 := (mem_filter.mp hq₁).2
      have hlt₂ : q₂.1 < q₂.2 := (mem_filter.mp hq₂).2
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      rcases lt_or_gt_of_ne (p.injective.ne hlt₁.ne) with a | a <;>
      rcases lt_or_gt_of_ne (p.injective.ne hlt₂.ne) with b | b
      · rw [min_eq_left a.le, min_eq_left b.le] at h1
        rw [max_eq_right a.le, max_eq_right b.le] at h2
        exact Prod.ext (p.injective h1) (p.injective h2)
      · rw [min_eq_left a.le, min_eq_right b.le] at h1
        rw [max_eq_right a.le, max_eq_left b.le] at h2
        have e1 := p.injective h1; have e2 := p.injective h2
        omega
      · rw [min_eq_right a.le, min_eq_left b.le] at h1
        rw [max_eq_left a.le, max_eq_right b.le] at h2
        have e1 := p.injective h1; have e2 := p.injective h2
        omega
      · rw [min_eq_right a.le, min_eq_right b.le] at h1
        rw [max_eq_left a.le, max_eq_left b.le] at h2
        exact Prod.ext (p.injective h2) (p.injective h1)
    · intro r hr
      have hlt : r.1 < r.2 := (mem_filter.mp hr).2
      let u := p.symm r.1; let v := p.symm r.2
      have hne : u ≠ v := p.symm.injective.ne hlt.ne
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨(u, v), by simp [P, h], ?_⟩
        simp [u, v, min_eq_left hlt.le, max_eq_right hlt.le]
      · refine ⟨(v, u), by simp [P, h], ?_⟩
        simp [u, v, min_eq_right hlt.le, max_eq_left hlt.le]
    · intro q hq
      have hlt : q.1 < q.2 := (mem_filter.mp hq).2
      rcases lt_or_gt_of_ne (p.injective.ne hlt.ne) with h | h
      · simp only [min_eq_left h.le, max_eq_right h.le]
        have h' : ((p q.1).val : ℤ) < ((p q.2).val : ℤ) := by exact_mod_cast h
        rw [abs_of_pos (by omega)]
      · simp only [min_eq_right h.le, max_eq_left h.le]
        have h' : ((p q.2).val : ℤ) < ((p q.1).val : ℤ) := by exact_mod_cast h
        rw [abs_of_neg (by omega)]; ring
  have hpos : (0 : ℤ) < ∏ q ∈ P, ((q.2.val : ℤ) - (q.1.val : ℤ)) := by
    refine Finset.prod_pos fun q hq => ?_
    have hlt : q.1 < q.2 := (mem_filter.mp hq).2
    have h' : (q.1.val : ℤ) < (q.2.val : ℤ) := by exact_mod_cast hlt
    omega
  rw [hlhs, habs_eq] at hperm
  have heq := mul_right_cancel₀ hpos.ne' hperm
  have hfilt : P.filter (fun q => p q.2 < p q.1) =
      (univ : Finset (Fin N × Fin N)).filter (fun q => q.1 < q.2 ∧ (p q.2).val < (p q.1).val) := by
    ext q
    simp only [P, mem_filter, mem_univ, true_and]
    rfl
  rw [← hfilt]
  exact heq.symm




abbrev P (n : ℕ) := Equiv.Perm (Fin (n + 1))

def hVal {n : ℕ} (a b : P n) (i : Fin (n + 1)) : ℕ :=
  (∑ j ∈ Ici i, (a j).val) - ∑ j ∈ Ici i, (b j).val

def tVal {n : ℕ} (a b : P n) (i : Fin (n + 1)) : ℕ :=
  (b i).val + hVal a b i - (a i).val

def okPair {n : ℕ} (a b : P n) : Prop :=
  ∀ i, (∑ j ∈ Ici i, (b j).val) ≤ (∑ j ∈ Ici i, (a j).val) ∧
    hVal a b i ≤ (a i).val ∧ (a i).val ≤ (b i).val + hVal a b i

def WVal {n : ℕ} (a b : P n) : ℕ :=
  ∏ i, (a i).val.choose (hVal a b i)

def SVal {n : ℕ} (a b : P n) : ℤ :=
  (a.sign : ℤ) * (b.sign : ℤ) * (-1 : ℤ) ^ (∑ i, hVal a b i)

-- Alternating vertex-list representation and local running-edge predicates

def verts {n : ℕ} (a b : P n) : List (Bool × ℕ) :=
  (List.finRange (n + 1)).flatMap fun i => [(false, (a i).val), (true, (b i).val)]

def listU (l : List (Bool × ℕ)) : List ℕ :=
  (l.filter fun x => !x.1).map Prod.snd

def listV (l : List (Bool × ℕ)) : List ℕ :=
  (l.filter fun x => x.1).map Prod.snd

def IsAlt : List (Bool × ℕ) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.1 ≠ y.1 ∧ IsAlt (y :: rest)

def AltList : List (Bool × ℕ) → Prop
  | [] => True
  | (false, _) :: (true, _) :: rest => AltList rest
  | _ => False

lemma altList_isAlt : ∀ l : List (Bool × ℕ), AltList l → IsAlt l
  | [] => fun _ => trivial
  | (false, _) :: (true, _) :: [] => fun _ => ⟨Bool.false_ne_true, trivial⟩
  | (false, _) :: (true, _) :: (false, u) :: (true, v) :: rest => fun h =>
      ⟨Bool.false_ne_true, Bool.false_ne_true.symm, altList_isAlt ((false, u) :: (true, v) :: rest) h⟩
  | (false, _) :: (true, _) :: (false, _) :: (false, _) :: _ => fun h => False.elim h
  | (false, _) :: (true, _) :: (false, _) :: [] => fun h => False.elim h
  | (false, _) :: (true, _) :: (true, _) :: _ => fun h => False.elim h
  | (false, _) :: (false, _) :: _ => fun h => False.elim h
  | (false, _) :: [] => fun h => False.elim h
  | (true, _) :: _ => fun h => False.elim h

lemma isAlt_left_of_append : ∀ {l₁ l₂ : List (Bool × ℕ)}, IsAlt (l₁ ++ l₂) → IsAlt l₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, h => ⟨h.1, isAlt_left_of_append h.2⟩

lemma isAlt_right_of_append : ∀ {l₁ l₂ : List (Bool × ℕ)}, IsAlt (l₁ ++ l₂) → IsAlt l₂
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: y :: xs, _, h => isAlt_right_of_append (l₁ := y :: xs) h.2

lemma isAlt_append_of_adj {l₁ l₂ : List (Bool × ℕ)}
    (h1 : IsAlt l₁) (h2 : IsAlt l₂)
    (hadj : ∀ (hn1 : l₁ ≠ []) (hn2 : l₂ ≠ []), (l₁.getLast hn1).1 ≠ (l₂.head hn2).1) :
    IsAlt (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => exact trivial
      | cons y ys => exact ⟨hadj (by simp) (by simp), h2⟩
    | cons y ys =>
      refine ⟨h1.1, ih h1.2 fun hn1 hn2 => ?_⟩
      simpa using hadj (by simp) hn2

lemma isAlt_reverse {l : List (Bool × ℕ)} (h : IsAlt l) : IsAlt l.reverse := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      rw [List.reverse_cons]
      refine isAlt_append_of_adj (ih h.2) trivial fun hn1 _ => ?_
      have hlast : (y :: ys).reverse.getLast hn1 = y := by simp
      rw [hlast]
      exact h.1.symm

lemma altList_of_isAlt : ∀ (l : List (Bool × ℕ)), IsAlt l →
    (∀ h : l ≠ [], (l.head h).1 = false ∧ (l.getLast h).1 = true) → AltList l
  | [], _, _ => trivial
  | [(false, _)], _, h => by have := (h (by simp)).2; simp at this
  | [(true, _)], _, h => by have := (h (by simp)).1; simp at this
  | (true, _) :: _ :: _, _, h => by have := (h (by simp)).1; simp at this
  | (false, _) :: (false, _) :: _, ha, _ => (ha.1 rfl).elim
  | (false, _) :: (true, _) :: [], _, _ => trivial
  | (false, _) :: (true, _) :: (true, _) :: _, ha, _ => (ha.2.1 rfl).elim
  | (false, _) :: (true, _) :: (false, u) :: rest, ha, h => by
      refine altList_of_isAlt ((false, u) :: rest) ha.2.2 fun _ => ⟨rfl, ?_⟩
      simpa using (h (by simp)).2

def runOk : ℕ → List (Bool × ℕ) → Prop
  | e, [] => e = 0
  | e, v :: vs => e ≤ v.2 ∧ runOk (v.2 - e) vs

def runPos : ℕ → List (Bool × ℕ) → Prop
  | e, [] => e = 0
  | e, [v] => e ≤ v.2 ∧ v.2 - e = 0
  | e, v :: w :: ws => e ≤ v.2 ∧ 0 < v.2 - e ∧ runPos (v.2 - e) (w :: ws)

def IsBlock (B : List (Bool × ℕ)) : Prop :=
  B ≠ [] ∧ IsAlt B ∧ runPos 0 B

def runHSum : ℕ → List (Bool × ℕ) → ℕ
  | _, [] => 0
  | e, (false, v) :: vs => runHSum (v - e) vs
  | e, (true, v) :: vs => (v - e) + runHSum (v - e) vs

def runWeight : ℕ → List (Bool × ℕ) → ℕ
  | _, [] => 1
  | e, (false, v) :: vs => v.choose e * runWeight (v - e) vs
  | e, (true, v) :: vs => runWeight (v - e) vs

def runWeightV : ℕ → List (Bool × ℕ) → ℕ
  | _, [] => 1
  | e, (false, v) :: vs => runWeightV (v - e) vs
  | e, (true, v) :: vs => v.choose (v - e) * runWeightV (v - e) vs

lemma runPos_imp_runOk : ∀ (e : ℕ) (l : List (Bool × ℕ)), runPos e l → runOk e l
  | _, [], h => h
  | _, [_], ⟨h1, h2⟩ => ⟨h1, h2⟩
  | e, v :: w :: ws, ⟨h1, _, h3⟩ => ⟨h1, runPos_imp_runOk (v.2 - e) (w :: ws) h3⟩

lemma runOk_append_of_zero {l₁ l₂ : List (Bool × ℕ)}
    (h1 : runOk 0 l₁) (h2 : runOk 0 l₂) : runOk 0 (l₁ ++ l₂) := by
  suffices aux : ∀ (e : ℕ) (xs : List (Bool × ℕ)), runOk e xs → runOk e (xs ++ l₂) from aux 0 l₁ h1
  intro e xs
  induction xs generalizing e with
  | nil => intro he; subst he; exact h2
  | cons v vs ih => intro ⟨h1', h2'⟩; exact ⟨h1', ih _ h2'⟩

lemma runHSum_append_of_zero {l₁ l₂ : List (Bool × ℕ)} (h1 : runOk 0 l₁) :
    runHSum 0 (l₁ ++ l₂) = runHSum 0 l₁ + runHSum 0 l₂ := by
  suffices aux : ∀ (e : ℕ) (xs : List (Bool × ℕ)), runOk e xs →
      runHSum e (xs ++ l₂) = runHSum e xs + runHSum 0 l₂ from aux 0 l₁ h1
  intro e xs
  induction xs generalizing e with
  | nil => intro he; subst he; simp [runHSum]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    intro ⟨_, h2'⟩
    cases s with
    | false => simp only [List.cons_append, runHSum, ih _ h2']
    | true => simp only [List.cons_append, runHSum, ih _ h2']; omega

lemma runWeight_append_of_zero {l₁ l₂ : List (Bool × ℕ)} (h1 : runOk 0 l₁) :
    runWeight 0 (l₁ ++ l₂) = runWeight 0 l₁ * runWeight 0 l₂ := by
  suffices aux : ∀ (e : ℕ) (xs : List (Bool × ℕ)), runOk e xs →
      runWeight e (xs ++ l₂) = runWeight e xs * runWeight 0 l₂ from aux 0 l₁ h1
  intro e xs
  induction xs generalizing e with
  | nil => intro he; subst he; simp [runWeight]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    intro ⟨_, h2'⟩
    cases s with
    | false => simp only [List.cons_append, runWeight, ih _ h2']; ring
    | true => simp only [List.cons_append, runWeight, ih _ h2']

lemma runWeightV_append_of_zero {l₁ l₂ : List (Bool × ℕ)} (h1 : runOk 0 l₁) :
    runWeightV 0 (l₁ ++ l₂) = runWeightV 0 l₁ * runWeightV 0 l₂ := by
  suffices aux : ∀ (e : ℕ) (xs : List (Bool × ℕ)), runOk e xs →
      runWeightV e (xs ++ l₂) = runWeightV e xs * runWeightV 0 l₂ from aux 0 l₁ h1
  intro e xs
  induction xs generalizing e with
  | nil => intro he; subst he; simp [runWeightV]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    intro ⟨_, h2'⟩
    cases s with
    | false => simp only [List.cons_append, runWeightV, ih _ h2']
    | true => simp only [List.cons_append, runWeightV, ih _ h2']; ring

lemma runOk_flatten {bs : List (List (Bool × ℕ))} (h : ∀ B ∈ bs, runOk 0 B) :
    runOk 0 bs.flatten := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
    rw [List.flatten_cons]
    exact runOk_append_of_zero (h B List.mem_cons_self)
      (ih fun C hC => h C (List.mem_cons_of_mem B hC))

lemma runHSum_flatten {bs : List (List (Bool × ℕ))} (h : ∀ B ∈ bs, runOk 0 B) :
    runHSum 0 bs.flatten = (bs.map (runHSum 0)).sum := by
  induction bs with
  | nil => simp [runHSum]
  | cons B bs ih =>
    rw [List.flatten_cons, List.map_cons, List.sum_cons,
        runHSum_append_of_zero (h B List.mem_cons_self),
        ih fun C hC => h C (List.mem_cons_of_mem B hC)]

lemma runWeight_flatten {bs : List (List (Bool × ℕ))} (h : ∀ B ∈ bs, runOk 0 B) :
    runWeight 0 bs.flatten = (bs.map (runWeight 0)).prod := by
  induction bs with
  | nil => simp [runWeight]
  | cons B bs ih =>
    rw [List.flatten_cons, List.map_cons, List.prod_cons,
        runWeight_append_of_zero (h B List.mem_cons_self),
        ih fun C hC => h C (List.mem_cons_of_mem B hC)]

lemma runWeightV_flatten {bs : List (List (Bool × ℕ))} (h : ∀ B ∈ bs, runOk 0 B) :
    runWeightV 0 bs.flatten = (bs.map (runWeightV 0)).prod := by
  induction bs with
  | nil => simp [runWeightV]
  | cons B bs ih =>
    rw [List.flatten_cons, List.map_cons, List.prod_cons,
        runWeightV_append_of_zero (h B List.mem_cons_self),
        ih fun C hC => h C (List.mem_cons_of_mem B hC)]

-- Splitting any valid vertex sequence into minimal blocks

def splitBlocksAux : ℕ → List (Bool × ℕ) → List (Bool × ℕ) → List (List (Bool × ℕ))
  | _, cur, [] => if cur.isEmpty then [] else [cur.reverse]
  | e, cur, v :: vs =>
    if v.2 - e = 0 then (v :: cur).reverse :: splitBlocksAux 0 [] vs
    else splitBlocksAux (v.2 - e) (v :: cur) vs

def splitBlocks (l : List (Bool × ℕ)) : List (List (Bool × ℕ)) :=
  splitBlocksAux 0 [] l

lemma splitBlocksAux_flatten (e : ℕ) (cur l : List (Bool × ℕ)) :
    (splitBlocksAux e cur l).flatten = cur.reverse ++ l := by
  induction l generalizing e cur with
  | nil =>
    cases cur with
    | nil => simp [splitBlocksAux]
    | cons x xs => simp [splitBlocksAux]
  | cons v vs ih =>
    simp only [splitBlocksAux]
    split_ifs
    · rw [List.flatten_cons, ih, List.reverse_nil, List.nil_append, List.reverse_cons,
          List.append_assoc, List.singleton_append]
    · rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

lemma splitBlocks_flatten (l : List (Bool × ℕ)) : (splitBlocks l).flatten = l := by
  simpa [splitBlocks] using splitBlocksAux_flatten 0 [] l

def PartialBlock : ℕ → List (Bool × ℕ) → ℕ → Prop
  | e, [], e' => e = e'
  | e, v :: vs, e' => e ≤ v.2 ∧ 0 < v.2 - e ∧ PartialBlock (v.2 - e) vs e'

lemma partialBlock_append_singleton {e e' : ℕ} {xs : List (Bool × ℕ)} {v : Bool × ℕ}
    (hp : PartialBlock e xs e') (hle : e' ≤ v.2) (hpos : 0 < v.2 - e') :
    PartialBlock e (xs ++ [v]) (v.2 - e') := by
  induction xs generalizing e with
  | nil => cases hp; exact ⟨hle, hpos, rfl⟩
  | cons u us ih => obtain ⟨h1, h2, h3⟩ := hp; exact ⟨h1, h2, ih h3⟩

lemma runPos_of_partialBlock_zero {e e' : ℕ} {xs : List (Bool × ℕ)} {v : Bool × ℕ}
    (hp : PartialBlock e xs e') (hle : e' ≤ v.2) (hz : v.2 - e' = 0) :
    runPos e (xs ++ [v]) := by
  induction xs generalizing e with
  | nil => cases hp; exact ⟨hle, hz⟩
  | cons u us ih =>
    obtain ⟨h1, h2, h3⟩ := hp
    cases us with
    | nil => cases h3; exact ⟨h1, h2, hle, hz⟩
    | cons w ws => exact ⟨h1, h2, ih h3⟩

lemma splitBlocksAux_blocks (e : ℕ) (cur l : List (Bool × ℕ))
    (hp : PartialBlock 0 cur.reverse e)
    (hok : runOk e l)
    (halt : IsAlt (cur.reverse ++ l))
    (hne : cur ≠ [] → 0 < e) :
    ∀ B ∈ splitBlocksAux e cur l, IsBlock B := by
  induction l generalizing e cur with
  | nil =>
    have he0 : e = 0 := hok
    have hcur : cur = [] := by
      by_contra hne'
      have := hne hne'
      omega
    subst hcur
    simp [splitBlocksAux]
  | cons v vs ih =>
    obtain ⟨hle, hok'⟩ := hok
    simp only [splitBlocksAux]
    split_ifs with hz
    · intro B hB
      rw [List.mem_cons] at hB
      rcases hB with rfl | hB
      · refine ⟨by simp, ?_, ?_⟩
        · rw [List.reverse_cons]
          have hsub : (cur.reverse ++ [v]) ++ vs = cur.reverse ++ (v :: vs) := by simp
          rw [← hsub] at halt
          exact isAlt_left_of_append halt
        · rw [List.reverse_cons]
          exact runPos_of_partialBlock_zero hp hle hz
      · have halt' : IsAlt vs := by
          have hsub : (cur.reverse ++ [v]) ++ vs = cur.reverse ++ (v :: vs) := by simp
          rw [← hsub] at halt
          exact isAlt_right_of_append halt
        have hok0 : runOk 0 vs := by rwa [hz] at hok'
        exact ih 0 [] rfl hok0 (by simpa using halt') (fun h => (h rfl).elim) B hB
    · have hpos : 0 < v.2 - e := by omega
      have hp' : PartialBlock 0 (v :: cur).reverse (v.2 - e) := by
        rw [List.reverse_cons]
        exact partialBlock_append_singleton hp hle hpos
      have halt' : IsAlt ((v :: cur).reverse ++ vs) := by
        simpa [List.reverse_cons, List.append_assoc] using halt
      exact ih (v.2 - e) (v :: cur) hp' hok' halt' (fun _ => hpos)

lemma splitBlocks_isBlock {l : List (Bool × ℕ)} (hok : runOk 0 l) (halt : IsAlt l) :
    ∀ B ∈ splitBlocks l, IsBlock B :=
  splitBlocksAux_blocks 0 [] l rfl hok (by simpa using halt) (fun h => (h rfl).elim)

private lemma splitBlocksAux_block_prefix (e : ℕ) (cur B rest : List (Bool × ℕ))
    (hB : runPos e B) (hBne : B ≠ []) :
    splitBlocksAux e cur (B ++ rest) = (cur.reverse ++ B) :: splitBlocksAux 0 [] rest := by
  induction B generalizing e cur with
  | nil => exact (hBne rfl).elim
  | cons v vs ih =>
    cases vs with
    | nil =>
      obtain ⟨_, hz⟩ := hB
      simp [splitBlocksAux, hz]
    | cons w ws =>
      obtain ⟨_, hpos, hrest⟩ := hB
      have hne : v.2 - e ≠ 0 := hpos.ne'
      rw [List.cons_append, splitBlocksAux, if_neg hne, ih (v.2 - e) (v :: cur) hrest (by simp)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

lemma splitBlocks_flatten_of_blocks {bs : List (List (Bool × ℕ))}
    (h : ∀ B ∈ bs, IsBlock B) : splitBlocks bs.flatten = bs := by
  induction bs with
  | nil => simp [splitBlocks, splitBlocksAux]
  | cons B bs ih =>
    have hB := h B List.mem_cons_self
    rw [List.flatten_cons, splitBlocks, splitBlocksAux_block_prefix 0 [] B bs.flatten hB.2.2 hB.1]
    simp only [List.reverse_nil, List.nil_append]
    congr 1
    exact ih fun C hC => h C (List.mem_cons_of_mem B hC)

-- Reversal of valid blocks

def runOkTo : ℕ → List (Bool × ℕ) → ℕ → Prop
  | e, [], f => e = f
  | e, v :: vs, f => e ≤ v.2 ∧ runOkTo (v.2 - e) vs f

def runPosTo : ℕ → List (Bool × ℕ) → ℕ → Prop
  | e, [], f => e = f
  | e, [v], f => e ≤ v.2 ∧ v.2 - e = f
  | e, v :: w :: ws, f => e ≤ v.2 ∧ 0 < v.2 - e ∧ runPosTo (v.2 - e) (w :: ws) f

lemma runPosTo_iff_runPos (e : ℕ) (B : List (Bool × ℕ)) : runPosTo e B 0 ↔ runPos e B := by
  induction B generalizing e with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons w ws => simp only [runPosTo, runPos, ih]

lemma runPosTo_append_singleton {e m f : ℕ} {B : List (Bool × ℕ)} {v : Bool × ℕ}
    (hB : runPosTo e B m) (hBne : B ≠ []) (hm : 0 < m) (hle : m ≤ v.2) (hf : v.2 - m = f) :
    runPosTo e (B ++ [v]) f := by
  induction B generalizing e with
  | nil => exact (hBne rfl).elim
  | cons u us ih =>
    cases us with
    | nil =>
      obtain ⟨h1, h2⟩ := hB
      exact ⟨h1, h2 ▸ hm, h2.symm ▸ hle, h2.symm ▸ hf⟩
    | cons w ws =>
      obtain ⟨h1, h2, h3⟩ := hB
      exact ⟨h1, h2, ih h3 (by simp)⟩

lemma runPosTo_reverse {e f : ℕ} {B : List (Bool × ℕ)} (hB : runPosTo e B f) :
    runPosTo f B.reverse e := by
  induction B generalizing e with
  | nil => simpa [runPosTo] using hB.symm
  | cons v vs ih =>
    cases vs with
    | nil => obtain ⟨h1, h2⟩ := hB; exact ⟨by omega, by omega⟩
    | cons w ws =>
      obtain ⟨h1, h2, h3⟩ := hB
      rw [List.reverse_cons]
      exact runPosTo_append_singleton (ih h3) (by simp) h2 (by omega) (by omega)

lemma isBlock_reverse {B : List (Bool × ℕ)} (hB : IsBlock B) : IsBlock B.reverse := by
  refine ⟨by simp [hB.1], isAlt_reverse hB.2.1, ?_⟩
  rw [← runPosTo_iff_runPos]
  exact runPosTo_reverse ((runPosTo_iff_runPos 0 B).mpr hB.2.2)

lemma runOkTo_iff_runOk (e : ℕ) (B : List (Bool × ℕ)) : runOkTo e B 0 ↔ runOk e B := by
  induction B generalizing e with
  | nil => rfl
  | cons v vs ih => simp only [runOkTo, runOk, ih]

lemma runOkTo_append {e m f : ℕ} {B₁ B₂ : List (Bool × ℕ)}
    (h1 : runOkTo e B₁ m) (h2 : runOkTo m B₂ f) : runOkTo e (B₁ ++ B₂) f := by
  induction B₁ generalizing e with
  | nil => cases h1; exact h2
  | cons v vs ih => exact ⟨h1.1, ih h1.2⟩

lemma runOkTo_reverse {e f : ℕ} {B : List (Bool × ℕ)} (hB : runOkTo e B f) :
    runOkTo f B.reverse e := by
  induction B generalizing e with
  | nil => simpa [runOkTo] using hB.symm
  | cons v vs ih =>
    have hle : e ≤ v.2 := hB.1
    rw [List.reverse_cons]
    refine runOkTo_append (ih hB.2) ⟨by omega, ?_⟩
    change v.2 - (v.2 - e) = e
    omega

lemma runHSum_append_to {e m : ℕ} {B₁ B₂ : List (Bool × ℕ)} (h1 : runOkTo e B₁ m) :
    runHSum e (B₁ ++ B₂) = runHSum e B₁ + runHSum m B₂ := by
  induction B₁ generalizing e with
  | nil => cases h1; simp [runHSum]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    cases s with
    | false => simp only [List.cons_append, runHSum, ih h1.2]
    | true => simp only [List.cons_append, runHSum, ih h1.2]; omega

lemma runWeight_append_to {e m : ℕ} {B₁ B₂ : List (Bool × ℕ)} (h1 : runOkTo e B₁ m) :
    runWeight e (B₁ ++ B₂) = runWeight e B₁ * runWeight m B₂ := by
  induction B₁ generalizing e with
  | nil => cases h1; simp [runWeight]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    cases s with
    | false => simp only [List.cons_append, runWeight, ih h1.2]; ring
    | true => simp only [List.cons_append, runWeight, ih h1.2]

lemma runWeight_reverse_to {e f : ℕ} {B : List (Bool × ℕ)} (hB : runOkTo e B f) :
    runWeight f B.reverse = runWeight e B := by
  induction B generalizing e with
  | nil => simp [runWeight]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    rw [List.reverse_cons, runWeight_append_to (runOkTo_reverse hB.2), ih hB.2]
    cases s with
    | false =>
      simp only [runWeight, mul_one]
      rw [Nat.choose_symm hB.1, mul_comm]
    | true => simp [runWeight]

lemma runWeight_reverse {B : List (Bool × ℕ)} (hB : runOk 0 B) :
    runWeight 0 B.reverse = runWeight 0 B :=
  runWeight_reverse_to ((runOkTo_iff_runOk 0 B).mpr hB)

lemma runHSum_add_reverse_to {e f : ℕ} {B : List (Bool × ℕ)} (hB : runOkTo e B f) :
    runHSum e B + runHSum f B.reverse = (listV B).sum := by
  induction B generalizing e with
  | nil => simp [runHSum, listV]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    rw [List.reverse_cons, runHSum_append_to (runOkTo_reverse hB.2)]
    have hih := ih hB.2
    have hle : e ≤ val := hB.1
    dsimp only at hih hle
    cases s with
    | false =>
      have hlv : listV ((false, val) :: vs) = listV vs := by simp [listV]
      rw [hlv]
      simp only [runHSum, add_zero]
      exact hih
    | true =>
      have hlv : listV ((true, val) :: vs) = val :: listV vs := by simp [listV]
      rw [hlv, List.sum_cons]
      simp only [runHSum, add_zero]
      omega

lemma runHSum_add_reverse {B : List (Bool × ℕ)} (hB : runOk 0 B) :
    runHSum 0 B + runHSum 0 B.reverse = (listV B).sum :=
  runHSum_add_reverse_to ((runOkTo_iff_runOk 0 B).mpr hB)

def altSum : List (Bool × ℕ) → ℤ
  | [] => 0
  | (false, v) :: vs => (v : ℤ) + altSum vs
  | (true, v) :: vs => -(v : ℤ) + altSum vs

lemma altSum_eq_sub (B : List (Bool × ℕ)) :
    altSum B = ((listU B).sum : ℤ) - ((listV B).sum : ℤ) := by
  induction B with
  | nil => simp [altSum, listU, listV]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    cases s <;> simp [altSum, listU, listV, ih] <;> ring

lemma altSum_runOkTo {e f : ℕ} {B : List (Bool × ℕ)} (hB : runOkTo e B f) (ha : IsAlt B) :
    ∀ s : Bool, B.head?.elim True (fun x => x.1 = s) →
      ∃ s' : Bool, altSum B + (if s' then -(f : ℤ) else (f : ℤ)) =
        (if s then -(e : ℤ) else (e : ℤ)) := by
  induction B generalizing e with
  | nil =>
    intro s _
    cases hB
    exact ⟨s, by simp [altSum]⟩
  | cons x xs ih =>
    rcases x with ⟨sx, vx⟩
    intro s hs
    dsimp only [List.head?, Option.elim] at hs
    subst hs
    have hle : e ≤ vx := hB.1
    have ha' : IsAlt xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact ha.2
    have hnext : xs.head?.elim True (fun y => y.1 = !sx) := by
      cases xs with
      | nil => trivial
      | cons y ys =>
        rcases y with ⟨sy, vy⟩
        dsimp only [List.head?, Option.elim]
        have hne : sx ≠ sy := ha.1
        cases sx <;> cases sy <;> simp_all
    obtain ⟨s', hs'⟩ := ih hB.2 ha' (!sx) hnext
    refine ⟨s', ?_⟩
    cases sx with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, altSum] at hs' ⊢
      have hez : ((vx - e : ℕ) : ℤ) = (vx : ℤ) - (e : ℤ) := by omega
      linarith
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, altSum] at hs' ⊢
      have hez : ((vx - e : ℕ) : ℤ) = (vx : ℤ) - (e : ℤ) := by omega
      linarith

lemma sumU_eq_sumV {B : List (Bool × ℕ)} (hB : runOk 0 B) (ha : IsAlt B) :
    (listU B).sum = (listV B).sum := by
  cases B with
  | nil => simp [listU, listV]
  | cons x xs =>
    obtain ⟨s', hs'⟩ := altSum_runOkTo ((runOkTo_iff_runOk 0 _).mpr hB) ha x.1 rfl
    simp only [Nat.cast_zero, neg_zero, ite_self, add_zero] at hs'
    rw [altSum_eq_sub] at hs'
    omega

-- Bridge between (a, b : Perm (Fin (n+1))) and verts a b

private lemma flatMap_singleton_list {α β : Type*} (f : α → β) (l : List α) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma listU_append (l₁ l₂ : List (Bool × ℕ)) : listU (l₁ ++ l₂) = listU l₁ ++ listU l₂ := by
  simp [listU]

lemma listV_append (l₁ l₂ : List (Bool × ℕ)) : listV (l₁ ++ l₂) = listV l₁ ++ listV l₂ := by
  simp [listV]

lemma listU_reverse (l : List (Bool × ℕ)) : listU l.reverse = (listU l).reverse := by
  simp [listU, List.filter_reverse, List.map_reverse]

lemma listV_reverse (l : List (Bool × ℕ)) : listV l.reverse = (listV l).reverse := by
  simp [listV, List.filter_reverse, List.map_reverse]

lemma listU_flatten (bs : List (List (Bool × ℕ))) :
    listU bs.flatten = (bs.map listU).flatten := by
  induction bs with
  | nil => simp [listU]
  | cons B bs ih => rw [List.flatten_cons, listU_append, ih, List.map_cons, List.flatten_cons]

lemma listV_flatten (bs : List (List (Bool × ℕ))) :
    listV bs.flatten = (bs.map listV).flatten := by
  induction bs with
  | nil => simp [listV]
  | cons B bs ih => rw [List.flatten_cons, listV_append, ih, List.map_cons, List.flatten_cons]

lemma listU_verts {n : ℕ} (a b : P n) :
    listU (verts a b) = List.ofFn (fun i : Fin (n + 1) => (a i).val) := by
  unfold verts listU
  rw [List.filter_flatMap, List.map_flatMap]
  have h1 : ∀ i : Fin (n + 1),
      List.map Prod.snd (List.filter (fun x : Bool × ℕ => !x.1)
        [(false, (a i).val), (true, (b i).val)]) = [(a i).val] := by
    intro i; simp
  simp_rw [h1]
  rw [flatMap_singleton_list]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.cast_mk]

lemma listV_verts {n : ℕ} (a b : P n) :
    listV (verts a b) = List.ofFn (fun i : Fin (n + 1) => (b i).val) := by
  unfold verts listV
  rw [List.filter_flatMap, List.map_flatMap]
  have h1 : ∀ i : Fin (n + 1),
      List.map Prod.snd (List.filter (fun x : Bool × ℕ => x.1)
        [(false, (a i).val), (true, (b i).val)]) = [(b i).val] := by
    intro i; simp
  simp_rw [h1]
  rw [flatMap_singleton_list]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.cast_mk]

lemma verts_inj {n : ℕ} {a₁ b₁ a₂ b₂ : P n} (h : verts a₁ b₁ = verts a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hu := congrArg listU h
  have hv := congrArg listV h
  rw [listU_verts, listU_verts] at hu
  rw [listV_verts, listV_verts] at hv
  have ha := List.ofFn_injective hu
  have hb := List.ofFn_injective hv
  constructor
  · ext i; exact congrFun ha i
  · ext i; exact congrFun hb i

lemma altList_verts {n : ℕ} (a b : P n) : AltList (verts a b) := by
  unfold verts
  suffices aux : ∀ l : List (Fin (n + 1)),
      AltList (l.flatMap fun i => [(false, (a i).val), (true, (b i).val)]) from aux _
  intro l
  induction l with
  | nil => trivial
  | cons i is ih => exact ih

lemma perm_of_listPerm {N : ℕ} (l : List ℕ) (hp : l.Perm (List.range N)) :
    ∃ p : Equiv.Perm (Fin N), List.ofFn (fun i : Fin N => (p i).val) = l := by
  have hlen : l.length = N := by simpa using hp.length_eq
  have hmem : ∀ i : Fin N, l[i.val]'(by omega) < N := fun i => by
    have : l[i.val]'(by omega) ∈ List.range N := hp.subset (List.getElem_mem _)
    exact List.mem_range.mp this
  let f : Fin N → Fin N := fun i => ⟨l[i.val]'(by omega), hmem i⟩
  have hnd : l.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Fin.val hij
    have hij' : (⟨i.val, by omega⟩ : Fin l.length) = ⟨j.val, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) hval
    exact Fin.ext (congrArg (Fin.val : Fin l.length → ℕ) hij')
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  simp [f]

lemma exists_pair_of_altList {n : ℕ} (l : List (Bool × ℕ)) (halt : AltList l)
    (hU : (listU l).Perm (List.range (n + 1)))
    (hV : (listV l).Perm (List.range (n + 1))) :
    ∃ a b : P n, verts a b = l := by
  obtain ⟨a, ha⟩ := perm_of_listPerm (listU l) hU
  obtain ⟨b, hb⟩ := perm_of_listPerm (listV l) hV
  refine ⟨a, b, ?_⟩
  -- Two AltLists with the same listU and listV are equal!
  suffices eq_of_uv : ∀ m : ℕ, ∀ l₁ l₂ : List (Bool × ℕ), l₁.length ≤ m →
      AltList l₁ → AltList l₂ → listU l₁ = listU l₂ → listV l₁ = listV l₂ → l₁ = l₂ by
    exact eq_of_uv (verts a b).length (verts a b) l le_rfl (altList_verts a b) halt
      ((listU_verts a b).trans ha) ((listV_verts a b).trans hb)
  intro m
  induction m with
  | zero =>
    intro l₁ l₂ hl₁ _ h2 hu _
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons x xs =>
        rcases x with ⟨s, u⟩
        cases s with
        | true => exact False.elim h2
        | false =>
          cases xs with
          | nil => exact False.elim h2
          | cons _ _ => simp [listU] at hu
    | cons _ _ => simp at hl₁
  | succ m ih =>
    intro l₁ l₂ hl₁ h1 h2 hu hv
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons x xs =>
        rcases x with ⟨s, u⟩
        cases s with
        | true => exact False.elim h2
        | false =>
          cases xs with
          | nil => exact False.elim h2
          | cons _ _ => simp [listU] at hu
    | cons x xs =>
      rcases x with ⟨s, u⟩
      cases s with
      | true => exact False.elim h1
      | false =>
        cases xs with
        | nil => exact False.elim h1
        | cons y ys =>
          rcases y with ⟨sy, v⟩
          cases sy with
          | false => exact False.elim h1
          | true =>
            cases l₂ with
            | nil => simp [listU] at hu
            | cons x2 xs2 =>
              rcases x2 with ⟨s2, u2⟩
              cases s2 with
              | true => exact False.elim h2
              | false =>
                cases xs2 with
                | nil => exact False.elim h2
                | cons y2 ys2 =>
                  rcases y2 with ⟨sy2, v2⟩
                  cases sy2 with
                  | false => exact False.elim h2
                  | true =>
                    simp only [listU, listV, List.filter_cons, Bool.not_false, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.cons.injEq] at hu hv
                    obtain ⟨rfl, hu'⟩ := hu
                    obtain ⟨rfl, hv'⟩ := hv
                    have hrest := ih ys ys2 (by simp at hl₁; omega) h1 h2 hu' hv'
                    rw [hrest]

def vertsFrom {n : ℕ} (a b : P n) (k : ℕ) : List (Bool × ℕ) :=
  ((List.finRange (n + 1)).drop k).flatMap fun i => [(false, (a i).val), (true, (b i).val)]

lemma vertsFrom_zero {n : ℕ} (a b : P n) : vertsFrom a b 0 = verts a b := by
  simp [vertsFrom, verts]

lemma vertsFrom_top {n : ℕ} (a b : P n) : vertsFrom a b (n + 1) = [] := by
  have hdrop : (List.finRange (n + 1)).drop (n + 1) = [] := List.drop_eq_nil_iff.mpr (by simp)
  rw [vertsFrom, hdrop]
  rfl

lemma vertsFrom_step {n : ℕ} (a b : P n) (i : Fin (n + 1)) :
    vertsFrom a b i.val =
      (false, (a i).val) :: (true, (b i).val) :: vertsFrom a b (i.val + 1) := by
  unfold vertsFrom
  have hlt : i.val < (List.finRange (n + 1)).length := by simp [i.isLt]
  have hdrop : (List.finRange (n + 1)).drop i.val =
      (List.finRange (n + 1))[i.val]'hlt :: (List.finRange (n + 1)).drop (i.val + 1) :=
    List.drop_eq_getElem_cons hlt
  have hget : (List.finRange (n + 1))[i.val]'hlt = i := by
    simp [List.getElem_finRange]
  rw [hdrop, hget]
  simp

lemma hVal_zero {n : ℕ} (a b : P n) : hVal a b 0 = 0 := by
  have hi : Ici (0 : Fin (n + 1)) = univ := by ext j; simp
  unfold hVal
  rw [hi, Equiv.sum_comp a Fin.val, Equiv.sum_comp b Fin.val, Nat.sub_self]

lemma hVal_succ_eq {n : ℕ} (a b : P n) (i : Fin n) (hok : okPair a b) :
    (b i.castSucc).val - ((a i.castSucc).val - hVal a b i.castSucc) = hVal a b i.succ := by
  have hi : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
    ext j
    rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hm : i.castSucc ∉ Ici i.succ := by simp
  have h1 := hok i.castSucc
  have h2 := hok i.succ
  unfold hVal at h1 h2 ⊢
  rw [hi, sum_insert hm, sum_insert hm] at h1 ⊢
  omega

lemma last_edge_zero {n : ℕ} (a b : P n) (hok : okPair a b) :
    (b (Fin.last n)).val - ((a (Fin.last n)).val - hVal a b (Fin.last n)) = 0 := by
  have hi : Ici (Fin.last n) = {Fin.last n} := by
    ext j
    rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
    omega
  have h1 := hok (Fin.last n)
  unfold hVal at h1 ⊢
  rw [hi, sum_singleton, sum_singleton] at h1 ⊢
  omega

lemma verts_properties {n : ℕ} (a b : P n) (hok : okPair a b) :
    runOk 0 (verts a b) ∧
    runHSum 0 (verts a b) = ∑ i : Fin (n + 1), hVal a b i ∧
    runWeight 0 (verts a b) = WVal a b ∧
    runWeightV 0 (verts a b) = ∏ i : Fin (n + 1), (b i).val.choose (tVal a b i) := by
  suffices aux : ∀ (d : ℕ) (hd : d ≤ n + 1),
      let k := n + 1 - d
      let e0 := if hk : k < n + 1 then hVal a b ⟨k, hk⟩ else 0
      runOk e0 (vertsFrom a b k) ∧
      runHSum e0 (vertsFrom a b k) =
        ∑ i : Fin (n + 1) with k < i.val, hVal a b i ∧
      runWeight e0 (vertsFrom a b k) =
        ∏ i : Fin (n + 1) with k ≤ i.val, (a i).val.choose (hVal a b i) ∧
      runWeightV e0 (vertsFrom a b k) =
        ∏ i : Fin (n + 1) with k ≤ i.val, (b i).val.choose (tVal a b i) by
    have h := aux (n + 1) le_rfl
    dsimp only at h
    have hsub : n + 1 - (n + 1) = 0 := Nat.sub_self _
    simp only [hsub, Nat.zero_lt_succ, ↓reduceDIte] at h
    have hz : hVal a b ⟨0, Nat.zero_lt_succ n⟩ = 0 := hVal_zero a b
    rw [hz, vertsFrom_zero] at h
    refine ⟨h.1, ?_, ?_, ?_⟩
    · rw [h.2.1]
      have hfilt : (univ.filter fun i : Fin (n + 1) => 0 < i.val) = univ.erase 0 := by
        ext i; simp [Fin.pos_iff_ne_zero]
      rw [hfilt, ← Finset.sum_erase_add _ _ (mem_univ 0), hVal_zero, add_zero]
    · rw [h.2.2.1]
      have : (univ.filter fun i : Fin (n + 1) => 0 ≤ i.val) = univ := by ext i; simp
      rw [this]; rfl
    · rw [h.2.2.2]
      have : (univ.filter fun i : Fin (n + 1) => 0 ≤ i.val) = univ := by ext i; simp
      rw [this]
  intro d
  induction d with
  | zero =>
    intro _
    dsimp only
    have hsub : n + 1 - 0 = n + 1 := Nat.sub_zero _
    simp only [hsub, lt_self_iff_false, ↓reduceDIte, vertsFrom_top]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · have : (univ.filter fun i : Fin (n + 1) => n + 1 < i.val) = ∅ := by
        ext i; simp
      rw [this]; simp [runHSum]
    · have : (univ.filter fun i : Fin (n + 1) => n + 1 ≤ i.val) = ∅ := by
        ext i; simp; omega
      rw [this]; simp [runWeight]
    · have : (univ.filter fun i : Fin (n + 1) => n + 1 ≤ i.val) = ∅ := by
        ext i; simp; omega
      rw [this]; simp [runWeightV]
  | succ d ih =>
    intro hd
    have hih := ih (by omega)
    dsimp only at hih ⊢
    let k := n + 1 - (d + 1)
    have hklt : k < n + 1 := by omega
    have hk1 : k + 1 = n + 1 - d := by omega
    let i : Fin (n + 1) := ⟨k, hklt⟩
    rw [dif_pos hklt]
    change runOk (hVal a b i) (vertsFrom a b i.val) ∧
      runHSum (hVal a b i) (vertsFrom a b i.val) = ∑ j : Fin (n + 1) with k < j.val, hVal a b j ∧
      runWeight (hVal a b i) (vertsFrom a b i.val) =
        ∏ j : Fin (n + 1) with k ≤ j.val, (a j).val.choose (hVal a b j) ∧
      runWeightV (hVal a b i) (vertsFrom a b i.val) =
        ∏ j : Fin (n + 1) with k ≤ j.val, (b j).val.choose (tVal a b j)
    rw [vertsFrom_step a b i]
    have hnext_e : (b i).val - ((a i).val - hVal a b i) =
        if hk' : k + 1 < n + 1 then hVal a b ⟨k + 1, hk'⟩ else 0 := by
      split_ifs with hk'
      · let j : Fin n := ⟨k, by omega⟩
        have hj1 : j.castSucc = i := Fin.ext rfl
        have hj2 : j.succ = ⟨k + 1, hk'⟩ := Fin.ext rfl
        rw [← hj1, ← hj2]
        exact hVal_succ_eq a b j hok
      · have hlast : i = Fin.last n := Fin.ext (by dsimp [i, k]; omega)
        rw [hlast]
        exact last_edge_zero a b hok
    have hle1 : hVal a b i ≤ (a i).val := (hok i).2.1
    have hle2 : (a i).val - hVal a b i ≤ (b i).val := by have := (hok i).2.2; omega
    have ht_eq : (b i).val - ((a i).val - hVal a b i) = tVal a b i := by
      unfold tVal; omega
    have hih' : runOk ((b i).val - ((a i).val - hVal a b i)) (vertsFrom a b (i.val + 1)) ∧
        runHSum ((b i).val - ((a i).val - hVal a b i)) (vertsFrom a b (i.val + 1)) =
          ∑ j : Fin (n + 1) with k + 1 < j.val, hVal a b j ∧
        runWeight ((b i).val - ((a i).val - hVal a b i)) (vertsFrom a b (i.val + 1)) =
          ∏ j : Fin (n + 1) with k + 1 ≤ j.val, (a j).val.choose (hVal a b j) ∧
        runWeightV ((b i).val - ((a i).val - hVal a b i)) (vertsFrom a b (i.val + 1)) =
          ∏ j : Fin (n + 1) with k + 1 ≤ j.val, (b j).val.choose (tVal a b j) := by
      rw [hnext_e]
      simpa only [← hk1, i] using hih
    refine ⟨⟨hle1, hle2, hih'.1⟩, ?_, ?_, ?_⟩
    · simp only [runHSum, hih'.2.1]
      rw [hnext_e]
      split_ifs with hk'
      · have hf : (univ.filter fun j : Fin (n + 1) => k < j.val) =
            insert ⟨k + 1, hk'⟩ (univ.filter fun j : Fin (n + 1) => k + 1 < j.val) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        have hnm : (⟨k + 1, hk'⟩ : Fin (n + 1)) ∉ (univ.filter fun j : Fin (n + 1) => k + 1 < j.val) := by
          simp
        rw [hf, sum_insert hnm]
      · have hf : (univ.filter fun j : Fin (n + 1) => k < j.val) =
            (univ.filter fun j : Fin (n + 1) => k + 1 < j.val) := by
          ext j; simp only [mem_filter, mem_univ, true_and]; omega
        rw [hf, zero_add]
    · simp only [runWeight, hih'.2.2.1]
      have hf : (univ.filter fun j : Fin (n + 1) => k ≤ j.val) =
          insert i (univ.filter fun j : Fin (n + 1) => k + 1 ≤ j.val) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; dsimp [i]; omega
      have hnm : i ∉ (univ.filter fun j : Fin (n + 1) => k + 1 ≤ j.val) := by
        simp [i]
      rw [hf, prod_insert hnm]
    · simp only [runWeightV]
      rw [hih'.2.2.2, ht_eq]
      have hf : (univ.filter fun j : Fin (n + 1) => k ≤ j.val) =
          insert i (univ.filter fun j : Fin (n + 1) => k + 1 ≤ j.val) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; dsimp [i]; omega
      have hnm : i ∉ (univ.filter fun j : Fin (n + 1) => k + 1 ≤ j.val) := by
        simp [i]
      rw [hf, prod_insert hnm]

lemma okPair_of_runOk_verts {n : ℕ} (a b : P n) (hr : runOk 0 (verts a b)) : okPair a b := by
  let edge : ℕ → ℕ := Nat.rec 0 fun k e =>
    if hk : k < n + 1 then (b ⟨k, hk⟩).val - ((a ⟨k, hk⟩).val - e) else 0
  have hstep : ∀ k, k ≤ n + 1 → runOk (edge k) (vertsFrom a b k) := by
    intro k
    induction k with
    | zero => intro _; simpa [edge, vertsFrom_zero] using hr
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let i : Fin (n + 1) := ⟨k, by omega⟩
      rw [vertsFrom_step a b i] at hprev
      have hedge : edge (k + 1) = (b i).val - ((a i).val - edge k) := by
        change (if hk' : k < n + 1 then (b ⟨k, hk'⟩).val - ((a ⟨k, hk'⟩).val - edge k) else 0) = _
        rw [dif_pos (by omega)]
      rw [hedge]
      exact hprev.2.2
  have hbounds : ∀ i : Fin (n + 1),
      edge i.val ≤ (a i).val ∧ (a i).val - edge i.val ≤ (b i).val ∧
      edge (i.val + 1) = (b i).val - ((a i).val - edge i.val) := by
    intro i
    have h := hstep i.val i.isLt.le
    rw [vertsFrom_step a b i] at h
    refine ⟨h.1, h.2.1, ?_⟩
    change (if hk' : i.val < n + 1 then (b ⟨i.val, hk'⟩).val - ((a ⟨i.val, hk'⟩).val - edge i.val) else 0) = _
    rw [dif_pos i.isLt]
  have hend : edge (n + 1) = 0 := by
    have h := hstep (n + 1) le_rfl
    rw [vertsFrom_top] at h
    exact h
  have hsum : ∀ i : Fin (n + 1),
      (∑ j ∈ Ici i, (b j).val) + edge i.val = ∑ j ∈ Ici i, (a j).val := by
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      have hi : Ici (Fin.last n) = {Fin.last n} := by
        ext j; rw [mem_Ici, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]; omega
      rw [hi, sum_singleton, sum_singleton]
      have hb := hbounds (Fin.last n)
      have hlast : edge ((Fin.last n).val + 1) = 0 := by simpa using hend
      omega
    | cast i ih =>
      have hi : Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
        ext j
        rw [mem_Ici, mem_insert, mem_Ici, Fin.le_def, Fin.ext_iff, Fin.le_def,
          Fin.val_castSucc, Fin.val_succ]
        omega
      have hm : i.castSucc ∉ Ici i.succ := by simp
      rw [hi, sum_insert hm, sum_insert hm]
      have hb := hbounds i.castSucc
      simp only [Fin.val_castSucc, Fin.val_succ] at hb ih ⊢
      omega
  intro i
  have hs := hsum i
  have hb := hbounds i
  have heq : hVal a b i = edge i.val := by unfold hVal; omega
  rw [heq]
  omega

lemma runWeight_eq_runWeightV_verts {n : ℕ} (a b : P n) (hok : okPair a b) :
    runWeight 0 (verts a b) = runWeightV 0 (verts a b) := by
  have hp := verts_properties a b hok
  rw [hp.2.2.1, hp.2.2.2]
  have shift : (∏ i, (tVal a b i).factorial) = ∏ i, (hVal a b i).factorial := by
    have h0 : hVal a b 0 = 0 := hVal_zero a b
    have hl : tVal a b (Fin.last n) = 0 := by
      have := last_edge_zero a b hok
      have := (hok (Fin.last n)).2.1
      have := (hok (Fin.last n)).2.2
      unfold tVal; omega
    have hs : ∀ i : Fin n, tVal a b i.castSucc = hVal a b i.succ := fun i => by
      have := hVal_succ_eq a b i hok
      have := (hok i.castSucc).2.1
      have := (hok i.castSucc).2.2
      unfold tVal; omega
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ (fun i => (hVal a b i).factorial), h0, hl, mul_comm]
    simp_rw [hs]
  have he (i : Fin (n + 1)) : (a i).val - hVal a b i = (b i).val - tVal a b i := by
    have := (hok i).2.1; have := (hok i).2.2; unfold tVal; omega
  have hb (i : Fin (n + 1)) : tVal a b i ≤ (b i).val := by
    have := (hok i).2.1; have := (hok i).2.2; unfold tVal; omega
  have x := prod_congr (s₁ := (univ : Finset (Fin (n + 1)))) rfl fun i _ =>
    Nat.choose_mul_factorial_mul_factorial (hok i).2.1
  have y := prod_congr (s₁ := (univ : Finset (Fin (n + 1)))) rfl fun i _ =>
    Nat.choose_mul_factorial_mul_factorial (hb i)
  simp only [prod_mul_distrib, shift, Equiv.prod_comp a (fun i => i.val.factorial),
    Equiv.prod_comp b (fun i => i.val.factorial), ← he] at x y
  have nz (g : Fin (n + 1) → ℕ) : (∏ i, (g i).factorial) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)
  exact mul_right_cancel₀ (nz (hVal a b))
    (mul_right_cancel₀ (nz (fun i => (a i).val - hVal a b i)) (x.trans y.symm))


-- Module 1 & 2a: oddSwap involution, zero-block decomposition, and move_zeros_to_front

lemma head_eq_of_eq {α : Type*} {l₁ l₂ : List α} (heq : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) :
    l₁.head h1 = l₂.head h2 := by subst heq; rfl

lemma getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (heq : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) :
    l₁.getLast h1 = l₂.getLast h2 := by subst heq; rfl

lemma verts_ne_nil {n : ℕ} (a b : P n) : verts a b ≠ [] := by
  intro h
  have := congrArg (fun l => (listU l).length) h
  rw [listU_verts] at this
  simp [listU] at this

lemma verts_head_fst {n : ℕ} (a b : P n) (h : verts a b ≠ []) :
    ((verts a b).head h).1 = false := by
  have hstep : verts a b = (false, (a 0).val) :: (true, (b 0).val) :: vertsFrom a b 1 := by
    rw [← vertsFrom_zero]
    exact vertsFrom_step a b 0
  rw [head_eq_of_eq hstep h (by simp)]
  rfl

lemma verts_getLast_fst {n : ℕ} (a b : P n) (h : verts a b ≠ []) :
    ((verts a b).getLast h).1 = true := by
  have hfr : List.finRange (n + 1) ≠ [] := by simp
  have hgl : (List.finRange (n + 1)).getLast hfr = Fin.last n := by
    rw [List.getLast_eq_getElem]; simp [Fin.last]
  have hdecomp : List.finRange (n + 1) = (List.finRange (n + 1)).dropLast ++ [Fin.last n] := by
    rw [← hgl]; exact (List.dropLast_append_getLast hfr).symm
  have hveq : verts a b = ((List.finRange (n + 1)).dropLast.flatMap fun i =>
      [(false, (a i).val), (true, (b i).val)]) ++ [(false, (a (Fin.last n)).val), (true, (b (Fin.last n)).val)] := by
    unfold verts
    conv_lhs => rw [hdecomp]
    simp
  rw [getLast_eq_of_eq hveq h (by simp)]
  simp

lemma listU_verts_perm_range {n : ℕ} (a b : P n) :
    (listU (verts a b)).Perm (List.range (n + 1)) := by
  rw [listU_verts]
  have h1 : (List.ofFn fun i : Fin (n + 1) => (a i).val).Perm
      (List.ofFn fun i : Fin (n + 1) => i.val) := by
    have hnd1 : (List.ofFn fun i : Fin (n + 1) => (a i).val).Nodup := by
      rw [List.nodup_ofFn]; exact Fin.val_injective.comp a.injective
    have hnd2 : (List.ofFn fun i : Fin (n + 1) => i.val).Nodup := by
      rw [List.nodup_ofFn]; exact Fin.val_injective
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
    simp only [List.mem_ofFn, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨a i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨a.symm i, by simp⟩
  have h2 : (List.ofFn fun i : Fin (n + 1) => i.val) = List.range (n + 1) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_ofFn, List.getElem_range]
  rwa [h2] at h1

lemma listV_verts_perm_range {n : ℕ} (a b : P n) :
    (listV (verts a b)).Perm (List.range (n + 1)) := by
  rw [listV_verts]
  have h1 : (List.ofFn fun i : Fin (n + 1) => (b i).val).Perm
      (List.ofFn fun i : Fin (n + 1) => i.val) := by
    have hnd1 : (List.ofFn fun i : Fin (n + 1) => (b i).val).Nodup := by
      rw [List.nodup_ofFn]; exact Fin.val_injective.comp b.injective
    have hnd2 : (List.ofFn fun i : Fin (n + 1) => i.val).Nodup := by
      rw [List.nodup_ofFn]; exact Fin.val_injective
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
    simp only [List.mem_ofFn, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨b i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨b.symm i, by simp⟩
  have h2 : (List.ofFn fun i : Fin (n + 1) => i.val) = List.range (n + 1) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_ofFn, List.getElem_range]
  rwa [h2] at h1

lemma SVal_eq_neg_one_pow {n : ℕ} (a b : P n) (hok : okPair a b) :
    SVal a b = (-1 : ℤ) ^ (invCount (listU (verts a b)) + invCount (listV (verts a b)) +
      runHSum 0 (verts a b)) := by
  unfold SVal
  rw [perm_sign_eq_invCount a, perm_sign_eq_invCount b, ← listU_verts a b, ← listV_verts a b,
      (verts_properties a b hok).2.1, ← pow_add, ← pow_add]

lemma SVal_ne_zero {n : ℕ} (a b : P n) : SVal a b ≠ 0 := by
  unfold SVal
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ (by decide))
  · exact Units.ne_zero _
  · exact Units.ne_zero _

lemma neg_one_pow_eq_of_mod_two {x y : ℕ} (h : x % 2 = y % 2) :
    (-1 : ℤ) ^ x = (-1 : ℤ) ^ y := by
  rw [← Nat.div_add_mod x 2, ← Nat.div_add_mod y 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

lemma neg_one_pow_eq_neg_of_mod_two {x y : ℕ} (h : (x + y) % 2 = 1) :
    (-1 : ℤ) ^ x = -((-1 : ℤ) ^ y) := by
  have hx : x % 2 = (y + 1) % 2 := by omega
  rw [neg_one_pow_eq_of_mod_two hx, pow_succ]
  ring

lemma isAlt_last_and_lengths : ∀ (B : List (Bool × ℕ)) (hne : B ≠ []), IsAlt B →
    ((B.getLast hne).1 = if B.length % 2 = 1 then (B.head hne).1 else !(B.head hne).1) ∧
    (if B.length % 2 = 0 then (listU B).length = (listV B).length
     else if (B.head hne).1 = false then (listU B).length = (listV B).length + 1
     else (listV B).length = (listU B).length + 1)
  | [], hne, _ => (hne rfl).elim
  | [(s, v)], _, _ => by
    cases s <;> simp [listU, listV]
  | (s1, v1) :: (s2, v2) :: rest, _, ha => by
    have hne12 : s1 ≠ s2 := ha.1
    have ih := isAlt_last_and_lengths ((s2, v2) :: rest) (by simp) ha.2
    have hlast : (((s1, v1) :: (s2, v2) :: rest).getLast (by simp)) =
        (((s2, v2) :: rest).getLast (by simp)) := by simp
    have hlen : ((s1, v1) :: (s2, v2) :: rest).length = ((s2, v2) :: rest).length + 1 := rfl
    have hlu : (listU ((s1, v1) :: (s2, v2) :: rest)).length =
        (if s1 = false then 1 else 0) + (listU ((s2, v2) :: rest)).length := by
      cases s1 <;> simp [listU, add_comm]
    have hlv : (listV ((s1, v1) :: (s2, v2) :: rest)).length =
        (if s1 = true then 1 else 0) + (listV ((s2, v2) :: rest)).length := by
      cases s1 <;> simp [listV, add_comm]
    have hs2 : s2 = !s1 := by cases s1 <;> cases s2 <;> simp_all
    rw [hlast, hlen, hlu, hlv]
    simp only [List.head_cons] at ih ⊢
    rw [hs2] at ih
    by_cases hp : ((s2, v2) :: rest).length % 2 = 0
    · have hp1 : (((s2, v2) :: rest).length + 1) % 2 = 1 := by omega
      have hp0 : (((s2, v2) :: rest).length + 1) % 2 ≠ 0 := by omega
      have hp2 : ((s2, v2) :: rest).length % 2 ≠ 1 := by omega
      simp only [hp, hp1, hp0, hp2, ↓reduceIte, Bool.not_not] at ih ⊢
      cases s1 <;> simp_all <;> omega
    · have hp1 : ((s2, v2) :: rest).length % 2 = 1 := by omega
      have hp0 : (((s2, v2) :: rest).length + 1) % 2 = 0 := by omega
      have hp2 : (((s2, v2) :: rest).length + 1) % 2 ≠ 1 := by omega
      simp only [hp, hp1, hp0, hp2, ↓reduceIte] at ih ⊢
      cases s1 <;> simp_all <;> omega

lemma isAlt_head_of_append {l₁ l₂ : List (Bool × ℕ)} (ha : IsAlt (l₁ ++ l₂))
    (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) : (l₁.getLast h1).1 ≠ (l₂.head h2).1 := by
  induction l₁ with
  | nil => exact (h1 rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => exact (h2 rfl).elim
      | cons y ys => exact ha.1
    | cons y ys =>
      simpa using ih ha.2 (by simp)

-- Generic splitFirst / splitFirstTwo / swapFirstTwo for involutions

def splitFirst {α : Type*} (p : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | x :: xs =>
    if p x then some ([], x, xs)
    else (splitFirst p xs).map fun t => (x :: t.1, t.2.1, t.2.2)

lemma splitFirst_spec {α : Type*} (p : α → Bool) :
    ∀ {l pre rest : List α} {x : α}, splitFirst p l = some (pre, x, rest) →
      l = pre ++ [x] ++ rest ∧ (∀ z ∈ pre, p z = false) ∧ p x = true
  | [], _, _, _, h => by simp [splitFirst] at h
  | a :: as, pre, rest, x, h => by
    simp only [splitFirst] at h
    split_ifs at h with ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, by simp, ha⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨pre', x', rest'⟩, hs, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨hl, hpre, hx⟩ := splitFirst_spec p hs
      refine ⟨by simpa using congrArg (a :: ·) hl, ?_, hx⟩
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Bool.eq_false_iff.mpr ha
      · exact hpre z hz

lemma splitFirst_of_decomp {α : Type*} (p : α → Bool) :
    ∀ {pre rest : List α} {x : α}, (∀ z ∈ pre, p z = false) → p x = true →
      splitFirst p (pre ++ [x] ++ rest) = some (pre, x, rest)
  | [], rest, x, _, hx => by simp [splitFirst, hx]
  | a :: as, rest, x, hpre, hx => by
    have ha : p a = false := hpre a List.mem_cons_self
    have has : ∀ z ∈ as, p z = false := fun z hz => hpre z (List.mem_cons_of_mem a hz)
    simp only [List.cons_append, splitFirst, ha, Bool.false_eq_true, ↓reduceIte]
    rw [splitFirst_of_decomp p has hx]
    rfl

lemma splitFirst_isSome_iff {α : Type*} (p : α → Bool) (l : List α) :
    (splitFirst p l).isSome ↔ 1 ≤ l.countP p := by
  induction l with
  | nil => simp [splitFirst]
  | cons a as ih =>
    simp only [splitFirst, List.countP_cons]
    split_ifs with ha
    · simp [ha]
    · simp only [Option.isSome_map, ih, ha, Bool.false_eq_true, ↓reduceIte, add_zero]

def splitFirstTwo {α : Type*} (p : α → Bool) (l : List α) :
    Option (List α × α × List α × α × List α) :=
  match splitFirst p l with
  | none => none
  | some (pre, x, rest) =>
    match splitFirst p rest with
    | none => none
    | some (mid, y, post) => some (pre, x, mid, y, post)

lemma splitFirstTwo_spec {α : Type*} (p : α → Bool) {l pre mid post : List α} {x y : α}
    (h : splitFirstTwo p l = some (pre, x, mid, y, post)) :
    l = pre ++ [x] ++ mid ++ [y] ++ post ∧
    (∀ z ∈ pre, p z = false) ∧ p x = true ∧
    (∀ z ∈ mid, p z = false) ∧ p y = true := by
  unfold splitFirstTwo at h
  cases h1 : splitFirst p l with
  | none => rw [h1] at h; simp at h
  | some t1 =>
    rcases t1 with ⟨pre1, x1, rest1⟩
    rw [h1] at h
    dsimp only at h
    cases h2 : splitFirst p rest1 with
    | none => rw [h2] at h; simp at h
    | some t2 =>
      rcases t2 with ⟨mid1, y1, post1⟩
      rw [h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hl1, hp1, hx1⟩ := splitFirst_spec p h1
      obtain ⟨hl2, hp2, hy1⟩ := splitFirst_spec p h2
      refine ⟨?_, hp1, hx1, hp2, hy1⟩
      rw [hl1, hl2]
      simp [List.append_assoc]

lemma splitFirstTwo_of_decomp {α : Type*} (p : α → Bool) {pre mid post : List α} {x y : α}
    (hpre : ∀ z ∈ pre, p z = false) (hx : p x = true)
    (hmid : ∀ z ∈ mid, p z = false) (hy : p y = true) :
    splitFirstTwo p (pre ++ [x] ++ mid ++ [y] ++ post) = some (pre, x, mid, y, post) := by
  unfold splitFirstTwo
  have h1 : pre ++ [x] ++ mid ++ [y] ++ post = pre ++ [x] ++ (mid ++ [y] ++ post) := by
    simp [List.append_assoc]
  rw [h1, splitFirst_of_decomp p hpre hx]
  dsimp only
  rw [splitFirst_of_decomp p hmid hy]

lemma splitFirstTwo_isSome_iff {α : Type*} (p : α → Bool) (l : List α) :
    (splitFirstTwo p l).isSome ↔ 2 ≤ l.countP p := by
  constructor
  · intro h
    obtain ⟨⟨pre, x, mid, y, post⟩, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl, _, hx, _, hy⟩ := splitFirstTwo_spec p hs
    simp [List.countP_append, hx, hy]
    omega
  · intro h
    have h1 : (splitFirst p l).isSome := (splitFirst_isSome_iff p l).mpr (by omega)
    obtain ⟨⟨pre, x, rest⟩, hs1⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨hl, hpre, hx⟩ := splitFirst_spec p hs1
    have hcnt : l.countP p = 1 + rest.countP p := by
      rw [hl, List.countP_append, List.countP_append, List.countP_singleton, hx]
      have h0 : pre.countP p = 0 := List.countP_eq_zero.mpr fun z hz => by
        rw [hpre z hz]; decide
      simp [h0]
    have h2 : (splitFirst p rest).isSome := (splitFirst_isSome_iff p rest).mpr (by omega)
    obtain ⟨⟨mid, y, post⟩, hs2⟩ := Option.isSome_iff_exists.mp h2
    simp [splitFirstTwo, hs1, hs2]

def swapFirstTwo {α : Type*} (p : α → Bool) (l : List α) : List α :=
  match splitFirstTwo p l with
  | none => l
  | some (pre, x, mid, y, post) => pre ++ [y] ++ mid ++ [x] ++ post

lemma swapFirstTwo_invol {α : Type*} (p : α → Bool) (l : List α) :
    swapFirstTwo p (swapFirstTwo p l) = l := by
  unfold swapFirstTwo
  cases h : splitFirstTwo p l with
  | none => simp [h]
  | some t =>
    rcases t with ⟨pre, x, mid, y, post⟩
    obtain ⟨hl, hpre, hx, hmid, hy⟩ := splitFirstTwo_spec p h
    dsimp only
    rw [splitFirstTwo_of_decomp p hpre hy hmid hx]
    exact hl.symm

lemma perm_swap_two {α : Type*} (pre mid post : List α) (X Y : α) :
    (pre ++ [Y] ++ mid ++ [X] ++ post).Perm (pre ++ [X] ++ mid ++ [Y] ++ post) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left pre ?_
  have hp1 : (Y :: (mid ++ (X :: post))).Perm (Y :: X :: (mid ++ post)) :=
    List.Perm.cons Y List.perm_middle
  have hp2 : (Y :: X :: (mid ++ post)).Perm (X :: Y :: (mid ++ post)) :=
    List.Perm.swap X Y _
  have hp3 : (X :: Y :: (mid ++ post)).Perm (X :: (mid ++ (Y :: post))) :=
    List.Perm.cons X List.perm_middle.symm
  simpa using hp1.trans (hp2.trans hp3)

-- Module 1: oddSwap involution on U-odd blocks

def isUOdd (B : List (Bool × ℕ)) : Bool :=
  decide (B.length % 2 = 1) && B.head?.elim false (fun x => !x.1)

def isVOdd (B : List (Bool × ℕ)) : Bool :=
  decide (B.length % 2 = 1) && B.head?.elim false (fun x => x.1)

lemma isUOdd_spec {B : List (Bool × ℕ)} (h : isUOdd B = true) :
    ∃ hne : B ≠ [], B.length % 2 = 1 ∧ (B.head hne).1 = false := by
  unfold isUOdd at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  cases B with
  | nil => simp at h
  | cons x xs =>
    refine ⟨by simp, h.1, ?_⟩
    simpa using h.2

lemma isVOdd_spec {B : List (Bool × ℕ)} (h : isVOdd B = true) :
    ∃ hne : B ≠ [], B.length % 2 = 1 ∧ (B.head hne).1 = true := by
  unfold isVOdd at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  cases B with
  | nil => simp at h
  | cons x xs =>
    refine ⟨by simp, h.1, ?_⟩
    simpa using h.2

lemma oddSwap_step {n : ℕ} (a b : P n) (hok : okPair a b)
    (h2 : 2 ≤ (splitBlocks (verts a b)).countP isUOdd) :
    ∃ a' b' : P n,
      verts a' b' = (swapFirstTwo isUOdd (splitBlocks (verts a b))).flatten ∧
      okPair a' b' ∧ WVal a' b' = WVal a b ∧ SVal a' b' = -SVal a b ∧
      2 ≤ (splitBlocks (verts a' b')).countP isUOdd := by
  set bs := splitBlocks (verts a b) with hbs_def
  have hflat : bs.flatten = verts a b := splitBlocks_flatten _
  have hv := verts_properties a b hok
  have halt_v : IsAlt (verts a b) := altList_isAlt _ (altList_verts a b)
  have hblks : ∀ B ∈ bs, IsBlock B := splitBlocks_isBlock hv.1 halt_v
  have hsome : (splitFirstTwo isUOdd bs).isSome := (splitFirstTwo_isSome_iff isUOdd bs).mpr h2
  obtain ⟨⟨pre, X, mid, Y, post⟩, hs⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hbs_eq, _, hX_u, _, hY_u⟩ := splitFirstTwo_spec isUOdd hs
  have hswap_eq : swapFirstTwo isUOdd bs = pre ++ [Y] ++ mid ++ [X] ++ post := by
    simp [swapFirstTwo, hs]
  set bs' := pre ++ [Y] ++ mid ++ [X] ++ post with hbs'_def
  have hperm_bs : bs'.Perm bs := by
    rw [hbs_eq, hbs'_def]
    exact perm_swap_two pre mid post X Y
  have hblks' : ∀ B ∈ bs', IsBlock B := fun B hB => hblks B (hperm_bs.subset hB)
  have hX_blk : IsBlock X := hblks X (by rw [hbs_eq]; simp)
  have hY_blk : IsBlock Y := hblks Y (by rw [hbs_eq]; simp)
  obtain ⟨hXne, hXodd, hXhd⟩ := isUOdd_spec hX_u
  obtain ⟨hYne, hYodd, hYhd⟩ := isUOdd_spec hY_u
  have hXlen := isAlt_last_and_lengths X hXne hX_blk.2.1
  have hYlen := isAlt_last_and_lengths Y hYne hY_blk.2.1
  have hXlast : (X.getLast hXne).1 = false := by simpa [hXodd, hXhd] using hXlen.1
  have hYlast : (Y.getLast hYne).1 = false := by simpa [hYodd, hYhd] using hYlen.1
  have hXU : (listU X).length = (listV X).length + 1 := by
    have h0 : X.length % 2 ≠ 0 := by omega
    simpa [h0, hXhd] using hXlen.2
  have hYU : (listU Y).length = (listV Y).length + 1 := by
    have h0 : Y.length % 2 ≠ 0 := by omega
    simpa [h0, hYhd] using hYlen.2
  set A := pre.flatten
  set M := mid.flatten
  set C := post.flatten
  have hf_bs : bs.flatten = A ++ X ++ M ++ Y ++ C := by
    rw [hbs_eq]; simp [A, M, C, List.append_assoc]
  have hf_bs' : bs'.flatten = A ++ Y ++ M ++ X ++ C := by
    rw [hbs'_def]; simp [A, M, C, List.append_assoc]
  have ha_full : IsAlt (A ++ X ++ M ++ Y ++ C) := by rwa [← hf_bs, hflat]
  -- M must be nonempty, start with true, end with true
  have hMne : M ≠ [] := by
    intro hMe
    have hXY : IsAlt (X ++ Y) := by
      have hsub : A ++ X ++ M ++ Y ++ C = A ++ (X ++ Y) ++ C := by
        simp [hMe, List.append_assoc]
      rw [hsub] at ha_full
      exact isAlt_right_of_append (isAlt_left_of_append ha_full)
    have hadj := isAlt_head_of_append hXY hXne hYne
    rw [hXlast, hYhd] at hadj
    exact hadj rfl
  have hMalt : IsAlt M := by
    have hsub : A ++ X ++ M ++ Y ++ C = (A ++ X) ++ M ++ (Y ++ C) := by simp [List.append_assoc]
    rw [hsub] at ha_full
    exact isAlt_right_of_append (isAlt_left_of_append ha_full)
  have hMhd : (M.head hMne).1 = true := by
    have hXM : IsAlt (X ++ M) := by
      have hsub : A ++ X ++ M ++ Y ++ C = A ++ (X ++ M) ++ (Y ++ C) := by simp [List.append_assoc]
      rw [hsub] at ha_full
      exact isAlt_right_of_append (isAlt_left_of_append ha_full)
    have hadj := isAlt_head_of_append hXM hXne hMne
    rw [hXlast] at hadj
    cases h : (M.head hMne).1 <;> simp_all
  have hMlast : (M.getLast hMne).1 = true := by
    have hMY : IsAlt (M ++ Y) := by
      have hsub : A ++ X ++ M ++ Y ++ C = (A ++ X) ++ (M ++ Y) ++ C := by simp [List.append_assoc]
      rw [hsub] at ha_full
      exact isAlt_right_of_append (isAlt_left_of_append ha_full)
    have hadj := isAlt_head_of_append hMY hMne hYne
    rw [hYhd] at hadj
    cases h : (M.getLast hMne).1 <;> simp_all
  have hMV : (listV M).length = (listU M).length + 1 := by
    have hMl := isAlt_last_and_lengths M hMne hMalt
    have hModd : M.length % 2 = 1 := by
      by_contra hne
      have h1 := hMl.1
      simp [hne, hMhd, hMlast] at h1
    have h0 : M.length % 2 ≠ 0 := by omega
    simpa [h0, hMhd] using hMl.2
  -- Show IsAlt bs'.flatten and AltList bs'.flatten
  have hAalt : IsAlt A := by
    have hsub : A ++ X ++ M ++ Y ++ C = A ++ (X ++ M ++ Y ++ C) := by simp [List.append_assoc]
    rw [hsub] at ha_full
    exact isAlt_left_of_append ha_full
  have hCalt : IsAlt C := by
    have hsub : A ++ X ++ M ++ Y ++ C = (A ++ X ++ M ++ Y) ++ C := by simp [List.append_assoc]
    rw [hsub] at ha_full
    exact isAlt_right_of_append ha_full
  have hAlast : ∀ hAne : A ≠ [], (A.getLast hAne).1 = true := fun hAne => by
    have hAX : IsAlt (A ++ X) := by
      have hsub : A ++ X ++ M ++ Y ++ C = (A ++ X) ++ (M ++ Y ++ C) := by simp [List.append_assoc]
      rw [hsub] at ha_full
      exact isAlt_left_of_append ha_full
    have hadj := isAlt_head_of_append hAX hAne hXne
    rw [hXhd] at hadj
    cases h : (A.getLast hAne).1 <;> simp_all
  have hChd : ∀ hCne : C ≠ [], (C.head hCne).1 = true := fun hCne => by
    have hYC : IsAlt (Y ++ C) := by
      have hsub : A ++ X ++ M ++ Y ++ C = (A ++ X ++ M) ++ (Y ++ C) := by simp [List.append_assoc]
      rw [hsub] at ha_full
      exact isAlt_right_of_append ha_full
    have hadj := isAlt_head_of_append hYC hYne hCne
    rw [hYlast] at hadj
    cases h : (C.head hCne).1 <;> simp_all
  have ha_bs' : IsAlt bs'.flatten := by
    rw [hf_bs']
    have hAY : IsAlt (A ++ Y) := isAlt_append_of_adj hAalt hY_blk.2.1 fun hAne _ => by
      rw [hAlast hAne, hYhd]; decide
    have hAYM : IsAlt ((A ++ Y) ++ M) := isAlt_append_of_adj hAY hMalt fun h1 _ => by
      have hgl : (A ++ Y).getLast h1 = Y.getLast hYne := by simp [hYne]
      rw [hgl, hYlast, hMhd]; decide
    have hAYMX : IsAlt (((A ++ Y) ++ M) ++ X) := isAlt_append_of_adj hAYM hX_blk.2.1 fun h1 _ => by
      have hgl : ((A ++ Y) ++ M).getLast h1 = M.getLast hMne := by simp [hMne]
      rw [hgl, hMlast, hXhd]; decide
    exact isAlt_append_of_adj hAYMX hCalt fun h1 hCne => by
      have hgl : (((A ++ Y) ++ M) ++ X).getLast h1 = X.getLast hXne := by simp [hXne]
      rw [hgl, hXlast, hChd hCne]; decide
  have halt_bs' : AltList bs'.flatten := by
    refine altList_of_isAlt bs'.flatten ha_bs' fun hne => ?_
    have hne' : A ++ Y ++ M ++ X ++ C ≠ [] := by rwa [← hf_bs']
    rw [head_eq_of_eq hf_bs' hne hne', getLast_eq_of_eq hf_bs' hne hne']
    constructor
    · by_cases hAe : A = []
      · have h1 : A ++ Y ++ M ++ X ++ C = Y ++ (M ++ X ++ C) := by simp [hAe, List.append_assoc]
        rw [head_eq_of_eq h1 hne' (by simp [hYne]), List.head_append_of_ne_nil hYne]
        exact hYhd
      · have h1 : A ++ Y ++ M ++ X ++ C = A ++ (Y ++ M ++ X ++ C) := by simp [List.append_assoc]
        have h2 : verts a b = A ++ (X ++ M ++ Y ++ C) := by
          rw [← hflat, hf_bs]; simp [List.append_assoc]
        rw [head_eq_of_eq h1 hne' (by simp [hAe]), List.head_append_of_ne_nil hAe]
        have hvf := verts_head_fst a b (verts_ne_nil a b)
        rw [head_eq_of_eq h2 (verts_ne_nil a b) (by simp [hAe]), List.head_append_of_ne_nil hAe] at hvf
        exact hvf
    · by_cases hCe : C = []
      · exfalso
        have h2 : verts a b = (A ++ X ++ M) ++ Y := by
          rw [← hflat, hf_bs, hCe]; simp [List.append_assoc]
        have hvt := verts_getLast_fst a b (verts_ne_nil a b)
        rw [getLast_eq_of_eq h2 (verts_ne_nil a b) (by simp [hYne])] at hvt
        have hgl : ((A ++ X ++ M) ++ Y).getLast (by simp [hYne]) = Y.getLast hYne := by simp [hYne]
        rw [hgl, hYlast] at hvt
        exact Bool.false_ne_true hvt
      · have hgl1 : (A ++ Y ++ M ++ X ++ C).getLast hne' = C.getLast hCe := by simp [hCe]
        have h2 : verts a b = (A ++ X ++ M ++ Y) ++ C := by rw [← hflat, hf_bs]
        have hvt := verts_getLast_fst a b (verts_ne_nil a b)
        rw [getLast_eq_of_eq h2 (verts_ne_nil a b) (by simp [hCe])] at hvt
        have hgl2 : ((A ++ X ++ M ++ Y) ++ C).getLast (by simp [hCe]) = C.getLast hCe := by simp [hCe]
        rw [hgl2] at hvt
        rw [hgl1]; exact hvt
  have hU_perm_bs : (listU bs'.flatten).Perm (listU (verts a b)) := by
    rw [← hflat, listU_flatten, listU_flatten]
    exact (hperm_bs.map listU).flatten
  have hV_perm_bs : (listV bs'.flatten).Perm (listV (verts a b)) := by
    rw [← hflat, listV_flatten, listV_flatten]
    exact (hperm_bs.map listV).flatten
  have hU_range := listU_verts_perm_range a b
  have hV_range := listV_verts_perm_range a b
  obtain ⟨a', b', hv'⟩ := exists_pair_of_altList bs'.flatten halt_bs'
    (hU_perm_bs.trans hU_range) (hV_perm_bs.trans hV_range)
  have hok_bs' : runOk 0 bs'.flatten := runOk_flatten fun B hB => runPos_imp_runOk 0 B (hblks' B hB).2.2
  have hok' : okPair a' b' := okPair_of_runOk_verts a' b' (hv'.symm ▸ hok_bs')
  have hv'_props := verts_properties a' b' hok'
  have hW_eq : WVal a' b' = WVal a b := by
    rw [← hv'_props.2.2.1, ← hv.2.2.1, hv', ← hflat,
        runWeight_flatten (fun B hB => runPos_imp_runOk 0 B (hblks' B hB).2.2),
        runWeight_flatten (fun B hB => runPos_imp_runOk 0 B (hblks B hB).2.2)]
    exact (hperm_bs.map (runWeight 0)).prod_eq
  have hH_eq : runHSum 0 (verts a' b') = runHSum 0 (verts a b) := by
    rw [hv', ← hflat,
        runHSum_flatten (fun B hB => runPos_imp_runOk 0 B (hblks' B hB).2.2),
        runHSum_flatten (fun B hB => runPos_imp_runOk 0 B (hblks B hB).2.2)]
    exact (hperm_bs.map (runHSum 0)).sum_eq
  have hndU : (listU (A ++ X ++ M ++ Y ++ C)).Nodup := by
    rw [← hf_bs, hflat]; exact hU_range.nodup_iff.mpr List.nodup_range
  have hndV : (listV (A ++ X ++ M ++ Y ++ C)).Nodup := by
    rw [← hf_bs, hflat]; exact hV_range.nodup_iff.mpr List.nodup_range
  have hdisj_of_nodup : ∀ {l1 l2 l3 l4 l5 : List ℕ},
      (l1 ++ l2 ++ l3 ++ l4 ++ l5).Nodup →
      (∀ x ∈ l2, x ∉ l3) ∧ (∀ m ∈ l3, m ∉ l4) ∧ (∀ x ∈ l2, x ∉ l4) := by
    intro l1 l2 l3 l4 l5 hnd
    have h234 : (l2 ++ l3 ++ l4).Nodup := by
      have h1 : ((l1 ++ (l2 ++ l3 ++ l4)) ++ l5).Nodup := by simpa [List.append_assoc] using hnd
      exact (List.nodup_append.mp (List.nodup_append.mp h1).1).2.1
    have h23 : (l2 ++ l3).Nodup := (List.nodup_append.mp h234).1
    have h23_4 := (List.nodup_append.mp h234).2.2
    refine ⟨fun x hx hm => (List.nodup_append.mp h23).2.2 x hx x hm rfl,
            fun m hm hy => h23_4 m (List.mem_append_right l2 hm) m hy rfl,
            fun x hx hy => h23_4 x (List.mem_append_left l3 hx) x hy rfl⟩
  simp only [listU_append] at hndU
  simp only [listV_append] at hndV
  obtain ⟨hXM_U, hMY_U, hXY_U⟩ := hdisj_of_nodup hndU
  obtain ⟨hXM_V, hMY_V, hXY_V⟩ := hdisj_of_nodup hndV
  have hmodU := invCount_swap_blocks (A := listU A) (B := listU C) hXM_U hMY_U hXY_U
  have hmodV := invCount_swap_blocks (A := listV A) (B := listV C) hXM_V hMY_V hXY_V
  have hS_neg : SVal a' b' = -SVal a b := by
    rw [SVal_eq_neg_one_pow a' b' hok', SVal_eq_neg_one_pow a b hok, hH_eq]
    have hu1 : listU (verts a b) = listU A ++ listU X ++ listU M ++ listU Y ++ listU C := by
      rw [← hflat, hf_bs]; simp [listU_append]
    have hu2 : listU (verts a' b') = listU A ++ listU Y ++ listU M ++ listU X ++ listU C := by
      rw [hv', hf_bs']; simp [listU_append]
    have hv1 : listV (verts a b) = listV A ++ listV X ++ listV M ++ listV Y ++ listV C := by
      rw [← hflat, hf_bs]; simp [listV_append]
    have hv2 : listV (verts a' b') = listV A ++ listV Y ++ listV M ++ listV X ++ listV C := by
      rw [hv', hf_bs']; simp [listV_append]
    rw [hu1, hu2, hv1, hv2]
    refine neg_one_pow_eq_neg_of_mod_two ?_
    have hsum_mod : ((invCount (listU A ++ listU Y ++ listU M ++ listU X ++ listU C) : ℤ) -
        (invCount (listU A ++ listU X ++ listU M ++ listU Y ++ listU C) : ℤ)) +
        ((invCount (listV A ++ listV Y ++ listV M ++ listV X ++ listV C) : ℤ) -
        (invCount (listV A ++ listV X ++ listV M ++ listV Y ++ listV C) : ℤ)) ≡
        (((listU X).length * (listU M).length + (listU Y).length * (listU M).length +
          (listU X).length * (listU Y).length : ℕ) : ℤ) +
        (((listV X).length * (listV M).length + (listV Y).length * (listV M).length +
          (listV X).length * (listV Y).length : ℕ) : ℤ) [ZMOD 2] := hmodU.add hmodV
    rw [hXU, hYU, hMV] at hsum_mod
    have hrhs : ((((listV X).length + 1) * (listU M).length + ((listV Y).length + 1) * (listU M).length +
        ((listV X).length + 1) * ((listV Y).length + 1) : ℕ) : ℤ) +
        (((listV X).length * ((listU M).length + 1) + (listV Y).length * ((listU M).length + 1) +
        (listV X).length * (listV Y).length : ℕ) : ℤ) =
        2 * (((listV X).length * (listU M).length + (listV Y).length * (listU M).length +
        (listU M).length + (listV X).length * (listV Y).length + (listV X).length + (listV Y).length : ℕ) : ℤ) + 1 := by
      push_cast; ring
    rw [hrhs] at hsum_mod
    rw [Int.ModEq] at hsum_mod
    omega
  refine ⟨a', b', by rw [hv', hswap_eq], hok', hW_eq, hS_neg, ?_⟩
  rw [hv', splitBlocks_flatten_of_blocks hblks', hperm_bs.countP_eq]
  exact h2

lemma sum_ge_two_uOdd_eq_zero {n : ℕ} (PW : ℕ → Prop) :
    ∑ p : P n × P n with okPair p.1 p.2 ∧ PW (WVal p.1 p.2) ∧
      2 ≤ (splitBlocks (verts p.1 p.2)).countP isUOdd,
      SVal p.1 p.2 * (WVal p.1 p.2 : ℤ) = 0 := by
  let S := (univ : Finset (P n × P n)).filter fun p =>
    okPair p.1 p.2 ∧ PW (WVal p.1 p.2) ∧ 2 ≤ (splitBlocks (verts p.1 p.2)).countP isUOdd
  change ∑ p ∈ S, SVal p.1 p.2 * (WVal p.1 p.2 : ℤ) = 0
  have hstep : ∀ p ∈ S, ∃ q ∈ S,
      verts q.1 q.2 = (swapFirstTwo isUOdd (splitBlocks (verts p.1 p.2))).flatten ∧
      WVal q.1 q.2 = WVal p.1 p.2 ∧ SVal q.1 q.2 = -SVal p.1 p.2 := by
    intro p hp
    have ⟨hok, hpw, h2⟩ := (mem_filter.mp hp).2
    obtain ⟨a', b', hv', hok', hW', hS', h2'⟩ := oddSwap_step p.1 p.2 hok h2
    refine ⟨(a', b'), mem_filter.mpr ⟨mem_univ _, hok', hW'.symm ▸ hpw, h2'⟩, hv', hW', hS'⟩
  let g : ∀ p ∈ S, P n × P n := fun p hp => Classical.choose (hstep p hp)
  refine Finset.sum_involution g ?_ ?_ ?_ ?_
  · intro p hp
    have hg := Classical.choose_spec (hstep p hp)
    rw [hg.2.2.1, hg.2.2.2]; ring
  · intro p hp _
    have hg := Classical.choose_spec (hstep p hp)
    intro heq
    have h1 : (g p hp).1 = p.1 := congrArg Prod.fst heq
    have h2 : (g p hp).2 = p.2 := congrArg Prod.snd heq
    have hs : SVal (g p hp).1 (g p hp).2 = -SVal p.1 p.2 := hg.2.2.2
    rw [h1, h2] at hs
    have hnz := SVal_ne_zero p.1 p.2
    omega
  · intro p hp
    exact (Classical.choose_spec (hstep p hp)).1
  · intro p hp
    have hg1 := Classical.choose_spec (hstep p hp)
    have hg2 := Classical.choose_spec (hstep (g p hp) hg1.1)
    have hokp := (mem_filter.mp hp).2.1
    have hblks_p : ∀ B ∈ splitBlocks (verts p.1 p.2), IsBlock B :=
      splitBlocks_isBlock (verts_properties p.1 p.2 hokp).1 (altList_isAlt _ (altList_verts p.1 p.2))
    have hperm1 : (swapFirstTwo isUOdd (splitBlocks (verts p.1 p.2))).Perm
        (splitBlocks (verts p.1 p.2)) := by
      unfold swapFirstTwo
      cases h : splitFirstTwo isUOdd (splitBlocks (verts p.1 p.2)) with
      | none => exact List.Perm.refl _
      | some t =>
        rcases t with ⟨pre, X, mid, Y, post⟩
        obtain ⟨heq, _, _, _, _⟩ := splitFirstTwo_spec isUOdd h
        rw [heq]
        exact perm_swap_two pre mid post X Y
    have hblks_q : ∀ B ∈ swapFirstTwo isUOdd (splitBlocks (verts p.1 p.2)), IsBlock B :=
      fun B hB => hblks_p B (hperm1.subset hB)
    have hv_eq : verts (g (g p hp) hg1.1).1 (g (g p hp) hg1.1).2 = verts p.1 p.2 := by
      rw [hg2.2.1, hg1.2.1, splitBlocks_flatten_of_blocks hblks_q, swapFirstTwo_invol,
          splitBlocks_flatten]
    obtain ⟨h1, h2⟩ := verts_inj hv_eq
    exact Prod.ext h1 h2

-- Module 2a: Zero-block decomposition when countP isUOdd < 2, and move_zeros_to_front

lemma runPos_pos_of_len_or_pos : ∀ {e : ℕ} {B : List (Bool × ℕ)},
    runPos e B → (2 ≤ B.length ∨ 0 < e) → ∀ x ∈ B, 0 < x.2
  | _, [], _, _, _, h => (List.not_mem_nil h).elim
  | e, [v], h, hcond, x, hx => by
    rw [List.mem_singleton] at hx; subst hx
    have he : 0 < e := by simp at hcond; exact hcond
    have hle : e ≤ x.2 := h.1
    omega
  | e, v :: w :: ws, h, _, x, hx => by
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := h.1; have := h.2.1; omega
    · exact runPos_pos_of_len_or_pos h.2.2 (Or.inr h.2.1) x hx

lemma block_eq_singleton_zero {B : List (Bool × ℕ)} {s : Bool}
    (hB : IsBlock B) (hz : (s, 0) ∈ B) : B = [(s, 0)] := by
  have hlt : B.length < 2 := by
    by_contra hge
    have hpos := runPos_pos_of_len_or_pos hB.2.2 (Or.inl (by omega)) (s, 0) hz
    exact lt_irrefl 0 hpos
  cases B with
  | nil => exact (hB.1 rfl).elim
  | cons x xs =>
    cases xs with
    | nil =>
      rw [List.mem_singleton] at hz; subst hz; rfl
    | cons _ _ => simp at hlt

lemma countP_uOdd_eq_vOdd {bs : List (List (Bool × ℕ))}
    (hblks : ∀ B ∈ bs, IsBlock B) (heq : (listU bs.flatten).length = (listV bs.flatten).length) :
    bs.countP isUOdd = bs.countP isVOdd := by
  have hbal : ∀ l : List (List (Bool × ℕ)), (∀ B ∈ l, IsBlock B) →
      (listU l.flatten).length + l.countP isVOdd = (listV l.flatten).length + l.countP isUOdd := by
    intro l hl
    induction l with
    | nil => simp [listU, listV]
    | cons B rest ih =>
      have hB := hl B List.mem_cons_self
      have hih := ih fun C hC => hl C (List.mem_cons_of_mem B hC)
      rw [List.flatten_cons, listU_append, listV_append, List.length_append, List.length_append,
          List.countP_cons, List.countP_cons]
      rcases B with _ | ⟨⟨sx, vx⟩, xs⟩
      · exact (hB.1 rfl).elim
      · have hlen := (isAlt_last_and_lengths ((sx, vx) :: xs) (by simp) hB.2.1).2
        by_cases hp : ((sx, vx) :: xs).length % 2 = 0
        · have hne1 : (xs.length + 1) % 2 ≠ 1 := by simp at hp; omega
          have hu : isUOdd ((sx, vx) :: xs) = false := by unfold isUOdd; simp [hne1]
          have hv : isVOdd ((sx, vx) :: xs) = false := by unfold isVOdd; simp [hne1]
          simp only [hp, ↓reduceIte] at hlen
          simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, add_zero]
          omega
        · have hodd : (xs.length + 1) % 2 = 1 := by simp at hp; omega
          simp only [hp, ↓reduceIte] at hlen
          cases sx with
          | false =>
            have hu : isUOdd ((false, vx) :: xs) = true := by simp [isUOdd, hodd]
            have hv : isVOdd ((false, vx) :: xs) = false := by simp [isVOdd]
            simp only [List.head_cons, ↓reduceIte] at hlen
            simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, add_zero]
            omega
          | true =>
            have hu : isUOdd ((true, vx) :: xs) = false := by simp [isUOdd]
            have hv : isVOdd ((true, vx) :: xs) = true := by simp [isVOdd, hodd]
            simp only [List.head_cons, Bool.true_eq_false, ↓reduceIte] at hlen
            simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, add_zero]
            omega
  have := hbal bs hblks
  omega

def isUVEven (B : List (Bool × ℕ)) : Prop :=
  IsBlock B ∧ B.length % 2 = 0 ∧ ∃ hne : B ≠ [], (B.head hne).1 = false

def isVUEven (B : List (Bool × ℕ)) : Prop :=
  IsBlock B ∧ B.length % 2 = 0 ∧ ∃ hne : B ≠ [], (B.head hne).1 = true

lemma isUVEven_reverse_iff {B : List (Bool × ℕ)} :
    isUVEven B.reverse ↔ isVUEven B := by
  constructor
  · rintro ⟨hB, heven, hne, hhd⟩
    have hB0 : IsBlock B := by simpa using isBlock_reverse hB
    have hne0 : B ≠ [] := by simpa using hne
    have hev0 : B.length % 2 = 0 := by simpa using heven
    have hgl : (B.getLast hne0).1 = false := by
      simpa [List.head_reverse] using hhd
    have hl := (isAlt_last_and_lengths B hne0 hB0.2.1).1
    have hne1 : B.length % 2 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte] at hl
    have hhd0 : (B.head hne0).1 = true := by
      cases h : (B.head hne0).1 <;> simp_all
    exact ⟨hB0, hev0, hne0, hhd0⟩
  · rintro ⟨hB, heven, hne, hhd⟩
    have hBr : IsBlock B.reverse := isBlock_reverse hB
    have hner : B.reverse ≠ [] := by simpa using hne
    have hevr : B.reverse.length % 2 = 0 := by simpa using heven
    have hl := (isAlt_last_and_lengths B hne hB.2.1).1
    have hne1 : B.length % 2 ≠ 1 := by omega
    simp only [hne1, hhd, ↓reduceIte, Bool.not_true] at hl
    have hhdr : (B.reverse.head hner).1 = false := by
      simpa [List.head_reverse] using hl
    exact ⟨hBr, hevr, hner, hhdr⟩

lemma listU_pos_of_mem_even {B : List (Bool × ℕ)} (hB : IsBlock B) (heven : B.length % 2 = 0) :
    ∀ x ∈ B, 0 < x.2 := by
  have h2 : 2 ≤ B.length := by
    have hne : B.length ≠ 0 := by intro h0; exact hB.1 (List.eq_nil_of_length_eq_zero h0)
    omega
  exact runPos_pos_of_len_or_pos hB.2.2 (Or.inl h2)

lemma blocks_decomp_of_lt_two_uOdd {n : ℕ} (a b : P n) (hok : okPair a b)
    (hlt : (splitBlocks (verts a b)).countP isUOdd < 2) :
    ∃ pre mid post : List (List (Bool × ℕ)),
      splitBlocks (verts a b) = pre ++ [[(false, 0)]] ++ mid ++ [[(true, 0)]] ++ post ∧
      (∀ B ∈ pre, isUVEven B) ∧ (∀ B ∈ mid, isVUEven B) ∧ (∀ B ∈ post, isUVEven B) := by
  set bs := splitBlocks (verts a b)
  have hflat : bs.flatten = verts a b := splitBlocks_flatten _
  have hv := verts_properties a b hok
  have halt_v : IsAlt (verts a b) := altList_isAlt _ (altList_verts a b)
  have hblks : ∀ B ∈ bs, IsBlock B := splitBlocks_isBlock hv.1 halt_v
  have hlenUV : (listU bs.flatten).length = (listV bs.flatten).length := by
    rw [hflat, listU_verts, listV_verts]; simp
  have hvOdd_eq : bs.countP isVOdd = bs.countP isUOdd := (countP_uOdd_eq_vOdd hblks hlenUV).symm
  have hzU_mem : (false, 0) ∈ verts a b := by
    have h0 : 0 ∈ listU (verts a b) := by
      rw [listU_verts, List.mem_ofFn]; exact ⟨a.symm 0, by simp⟩
    unfold listU at h0; rw [List.mem_map] at h0
    obtain ⟨⟨s, v⟩, hm, rfl⟩ := h0; rw [List.mem_filter] at hm
    cases s with
    | false => exact hm.1
    | true => simp at hm
  have hzV_mem : (true, 0) ∈ verts a b := by
    have h0 : 0 ∈ listV (verts a b) := by
      rw [listV_verts, List.mem_ofFn]; exact ⟨b.symm 0, by simp⟩
    unfold listV at h0; rw [List.mem_map] at h0
    obtain ⟨⟨s, v⟩, hm, rfl⟩ := h0; rw [List.mem_filter] at hm
    cases s with
    | false => simp at hm
    | true => exact hm.1
  have hU0_mem : [(false, 0)] ∈ bs := by
    rw [← hflat, List.mem_flatten] at hzU_mem
    obtain ⟨B, hB, hx⟩ := hzU_mem
    rwa [block_eq_singleton_zero (hblks B hB) hx] at hB
  have hV0_mem : [(true, 0)] ∈ bs := by
    rw [← hflat, List.mem_flatten] at hzV_mem
    obtain ⟨B, hB, hx⟩ := hzV_mem
    rwa [block_eq_singleton_zero (hblks B hB) hx] at hB
  have huOdd_ge1 : 1 ≤ bs.countP isUOdd := by
    have : 0 < bs.countP isUOdd := List.countP_pos_iff.mpr ⟨[(false, 0)], hU0_mem, by decide⟩
    omega
  have huOdd_eq1 : bs.countP isUOdd = 1 := by omega
  have hvOdd_eq1 : bs.countP isVOdd = 1 := by omega
  obtain ⟨⟨pre, X, rest⟩, hs1⟩ := Option.isSome_iff_exists.mp
    ((splitFirst_isSome_iff isUOdd bs).mpr huOdd_ge1)
  obtain ⟨hbs1, hpre_noU, hX_u⟩ := splitFirst_spec isUOdd hs1
  have hX_eq : X = [(false, 0)] := by
    by_contra hne
    have hmem' : [(false, 0)] ∈ pre ++ rest := by
      have hm := hU0_mem; rw [hbs1] at hm
      simp only [List.mem_append, List.mem_singleton] at hm ⊢
      rcases hm with (h | h) | h
      · exact Or.inl h
      · exact (hne h.symm).elim
      · exact Or.inr h
    have hc : bs.countP isUOdd = pre.countP isUOdd + 1 + rest.countP isUOdd := by
      rw [hbs1]; simp [List.countP_append, hX_u]; omega
    have hpos : 0 < (pre ++ rest).countP isUOdd :=
      List.countP_pos_iff.mpr ⟨[(false, 0)], hmem', by decide⟩
    rw [List.countP_append] at hpos; omega
  subst hX_eq
  have hrest_noU : ∀ B ∈ rest, isUOdd B = false := by
    have hc : bs.countP isUOdd = pre.countP isUOdd + 1 + rest.countP isUOdd := by
      rw [hbs1]; simp [List.countP_append, isUOdd]; omega
    have hz : rest.countP isUOdd = 0 := by omega
    intro B hB
    exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz B hB)
  have heven_chain : ∀ (l : List (List (Bool × ℕ))) (s : Bool),
      (∀ B ∈ l, IsBlock B ∧ B.length % 2 = 0) → IsAlt l.flatten →
      (∀ h : l.flatten ≠ [], (l.flatten.head h).1 = s) →
      (∀ B ∈ l, ∃ hne : B ≠ [], (B.head hne).1 = s) ∧
      (∀ h : l.flatten ≠ [], (l.flatten.getLast h).1 = !s) := by
    intro l s hl halt hhd
    induction l with
    | nil => exact ⟨by simp, fun h => (h rfl).elim⟩
    | cons B rest' ih =>
      have hB := hl B List.mem_cons_self
      have hBne : B ≠ [] := hB.1.1
      have hB_hd : (B.head hBne).1 = s := by
        have h1 : (B :: rest').flatten ≠ [] := by rw [List.flatten_cons]; simp [hBne]
        have h2 := hhd h1
        rw [head_eq_of_eq (List.flatten_cons) h1 (by simp [hBne]), List.head_append_of_ne_nil hBne] at h2
        exact h2
      have hB_last : (B.getLast hBne).1 = !s := by
        have h0 := (isAlt_last_and_lengths B hBne hB.1.2.1).1
        have hne1 : B.length % 2 ≠ 1 := by omega
        simpa [hne1, hB_hd] using h0
      have halt_rest : IsAlt rest'.flatten := by
        rw [List.flatten_cons] at halt; exact isAlt_right_of_append halt
      have hhd_rest : ∀ h : rest'.flatten ≠ [], (rest'.flatten.head h).1 = s := fun h => by
        rw [List.flatten_cons] at halt
        have hadj := isAlt_head_of_append halt hBne h
        rw [hB_last] at hadj
        cases s <;> cases h' : (rest'.flatten.head h).1 <;> simp_all
      obtain ⟨hrest_hd, hrest_last⟩ := ih (fun C hC => hl C (List.mem_cons_of_mem B hC)) halt_rest hhd_rest
      refine ⟨?_, ?_⟩
      · intro C hC
        rw [List.mem_cons] at hC
        rcases hC with rfl | hC
        · exact ⟨hBne, hB_hd⟩
        · exact hrest_hd C hC
      · intro hne
        rw [getLast_eq_of_eq List.flatten_cons hne (by simp [hBne])]
        by_cases hre : rest'.flatten = []
        · have hgl : (B ++ rest'.flatten).getLast (by simp [hBne]) = B.getLast hBne := by simp [hre]
          rw [hgl]; exact hB_last
        · have hgl : (B ++ rest'.flatten).getLast (by simp [hBne]) = rest'.flatten.getLast hre := by
            simp [hre]
          rw [hgl]; exact hrest_last hre
  have heven_of_no : ∀ B, IsBlock B → isUOdd B = false → isVOdd B = false → B.length % 2 = 0 := by
    intro B hB hU hV
    by_contra hodd
    have h1 : B.length % 2 = 1 := by omega
    rcases B with _ | ⟨⟨sx, vx⟩, xs⟩
    · exact hB.1 rfl
    · cases sx with
      | false => simp [isUOdd] at hU; simp at h1; omega
      | true => simp [isVOdd] at hV; simp at h1; omega
  have hV0_in_rest : [(true, 0)] ∈ rest := by
    have hm := hV0_mem; rw [hbs1] at hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hpre_v | hcontra) | hrest_v
    · exfalso
      obtain ⟨⟨pre1, V0, pre2⟩, hsV⟩ := Option.isSome_iff_exists.mp
        ((splitFirst_isSome_iff isVOdd pre).mpr (by
          have : 0 < pre.countP isVOdd := List.countP_pos_iff.mpr ⟨[(true, 0)], hpre_v, by decide⟩
          omega))
      obtain ⟨hpre_eq, hpre1_noV, hV0_v⟩ := splitFirst_spec isVOdd hsV
      have hpre1_even : ∀ B ∈ pre1, IsBlock B ∧ B.length % 2 = 0 := by
        intro B hB
        have hBm : B ∈ pre := by rw [hpre_eq]; simp [hB]
        have hB_blk : IsBlock B := hblks B (by rw [hbs1]; simp [hBm])
        exact ⟨hB_blk, heven_of_no B hB_blk (hpre_noU B hBm) (hpre1_noV B hB)⟩
      have halt_pre1V : IsAlt (pre1.flatten ++ V0) := by
        have hsub : bs.flatten = (pre1.flatten ++ V0) ++ (pre2.flatten ++ [(false, 0)] ++ rest.flatten) := by
          rw [hbs1, hpre_eq]; simp [List.append_assoc]
        rw [hflat] at hsub; rw [hsub] at halt_v
        exact isAlt_left_of_append halt_v
      obtain ⟨hVne, _, hVhd⟩ := isVOdd_spec hV0_v
      have hhd_pre1 : ∀ h : pre1.flatten ≠ [], (pre1.flatten.head h).1 = false := fun h => by
        have hsub : verts a b = pre1.flatten ++ (V0 ++ pre2.flatten ++ [(false, 0)] ++ rest.flatten) := by
          rw [← hflat, hbs1, hpre_eq]; simp [List.append_assoc]
        have hvf := verts_head_fst a b (verts_ne_nil a b)
        rw [head_eq_of_eq hsub (verts_ne_nil a b) (by simp [h]), List.head_append_of_ne_nil h] at hvf
        exact hvf
      by_cases hp1 : pre1.flatten = []
      · have hsub : verts a b = V0 ++ (pre2.flatten ++ [(false, 0)] ++ rest.flatten) := by
          rw [← hflat, hbs1, hpre_eq]; simp [hp1, List.append_assoc]
        have hvf := verts_head_fst a b (verts_ne_nil a b)
        rw [head_eq_of_eq hsub (verts_ne_nil a b) (by simp [hVne]), List.head_append_of_ne_nil hVne,
            hVhd] at hvf
        exact Bool.false_ne_true hvf.symm
      · have hlast1 := (heven_chain pre1 false hpre1_even (isAlt_left_of_append halt_pre1V) hhd_pre1).2 hp1
        have hadj := isAlt_head_of_append halt_pre1V hp1 hVne
        rw [hlast1, hVhd] at hadj; exact hadj rfl
    · simp at hcontra
    · exact hrest_v
  obtain ⟨⟨mid, Y, post⟩, hs2⟩ := Option.isSome_iff_exists.mp
    ((splitFirst_isSome_iff isVOdd rest).mpr (by
      have : 0 < rest.countP isVOdd := List.countP_pos_iff.mpr ⟨[(true, 0)], hV0_in_rest, by decide⟩
      omega))
  obtain ⟨hrest_eq, hmid_noV, hY_v⟩ := splitFirst_spec isVOdd hs2
  have hY_eq : Y = [(true, 0)] := by
    by_contra hne
    have hmem' : [(true, 0)] ∈ mid ++ post := by
      have hm := hV0_in_rest; rw [hrest_eq] at hm
      simp only [List.mem_append, List.mem_singleton] at hm ⊢
      rcases hm with (h | h) | h
      · exact Or.inl h
      · exact (hne h.symm).elim
      · exact Or.inr h
    have hc : bs.countP isVOdd = pre.countP isVOdd + mid.countP isVOdd + 1 + post.countP isVOdd := by
      have h0 : isVOdd [(false, 0)] = false := by decide
      rw [hbs1, hrest_eq]
      simp only [List.countP_append, List.countP_singleton, h0, hY_v, Bool.false_eq_true, ↓reduceIte]
      omega
    have hpos : 0 < (mid ++ post).countP isVOdd :=
      List.countP_pos_iff.mpr ⟨[(true, 0)], hmem', by decide⟩
    rw [List.countP_append] at hpos; omega
  subst hY_eq
  have hbs_full : bs = pre ++ [[(false, 0)]] ++ mid ++ [[(true, 0)]] ++ post := by
    rw [hbs1, hrest_eq]; simp [List.append_assoc]
  have hnoV_pre_post : pre.countP isVOdd = 0 ∧ post.countP isVOdd = 0 := by
    have hc : bs.countP isVOdd = pre.countP isVOdd + mid.countP isVOdd + 1 + post.countP isVOdd := by
      have h0 : isVOdd [(false, 0)] = false := by decide
      have h1 : isVOdd [(true, 0)] = true := by decide
      rw [hbs_full]
      simp only [List.countP_append, List.countP_singleton, h0, h1, Bool.false_eq_true, ↓reduceIte]
      omega
    omega
  have hpre_ev : ∀ B ∈ pre, IsBlock B ∧ B.length % 2 = 0 := fun B hB =>
    ⟨hblks B (by rw [hbs_full]; simp [hB]),
     heven_of_no B (hblks B (by rw [hbs_full]; simp [hB])) (hpre_noU B hB)
       (Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hnoV_pre_post.1 B hB))⟩
  have hmid_ev : ∀ B ∈ mid, IsBlock B ∧ B.length % 2 = 0 := fun B hB =>
    ⟨hblks B (by rw [hbs_full]; simp [hB]),
     heven_of_no B (hblks B (by rw [hbs_full]; simp [hB]))
       (hrest_noU B (by rw [hrest_eq]; simp [hB])) (hmid_noV B hB)⟩
  have hpost_ev : ∀ B ∈ post, IsBlock B ∧ B.length % 2 = 0 := fun B hB =>
    ⟨hblks B (by rw [hbs_full]; simp [hB]),
     heven_of_no B (hblks B (by rw [hbs_full]; simp [hB]))
       (hrest_noU B (by rw [hrest_eq]; simp [hB]))
       (Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hnoV_pre_post.2 B hB))⟩
  have hf_full : verts a b = pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten := by
    rw [← hflat, hbs_full]; simp [List.append_assoc]
  rw [hf_full] at halt_v
  have hpre_ch := heven_chain pre false hpre_ev
    (isAlt_left_of_append (by simpa [List.append_assoc] using halt_v))
    (fun h => by
      have hsub : verts a b = pre.flatten ++ ([(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten) := by
        rw [hf_full]; simp [List.append_assoc]
      have hvf := verts_head_fst a b (verts_ne_nil a b)
      rw [head_eq_of_eq hsub (verts_ne_nil a b) (by simp [h]), List.head_append_of_ne_nil h] at hvf
      exact hvf)
  have hmid_ch := heven_chain mid true hmid_ev
    (by
      have hsub : pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten =
          (pre.flatten ++ [(false, 0)]) ++ mid.flatten ++ ([(true, 0)] ++ post.flatten) := by
        simp [List.append_assoc]
      rw [hsub] at halt_v
      exact isAlt_right_of_append (isAlt_left_of_append halt_v))
    (fun h => by
      have hsub : pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten =
          pre.flatten ++ ([(false, 0)] ++ mid.flatten) ++ ([(true, 0)] ++ post.flatten) := by
        simp [List.append_assoc]
      rw [hsub] at halt_v
      have h2 := isAlt_right_of_append (isAlt_left_of_append halt_v)
      have hadj := isAlt_head_of_append h2 (by simp) h
      cases h' : (mid.flatten.head h).1 <;> simp_all)
  have hpost_ch := heven_chain post false hpost_ev
    (isAlt_right_of_append halt_v)
    (fun h => by
      have hsub : pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten =
          (pre.flatten ++ [(false, 0)] ++ mid.flatten) ++ ([(true, 0)] ++ post.flatten) := by
        simp [List.append_assoc]
      rw [hsub] at halt_v
      have h2 := isAlt_right_of_append halt_v
      have hadj := isAlt_head_of_append h2 (by simp) h
      cases h' : (post.flatten.head h).1 <;> simp_all)
  exact ⟨pre, mid, post, hbs_full,
    fun B hB => ⟨(hpre_ev B hB).1, (hpre_ev B hB).2, hpre_ch.1 B hB⟩,
    fun B hB => ⟨(hmid_ev B hB).1, (hmid_ev B hB).2, hmid_ch.1 B hB⟩,
    fun B hB => ⟨(hpost_ev B hB).1, (hpost_ev B hB).2, hpost_ch.1 B hB⟩⟩

-- Module 2b: move_zeros_to_front parity identity

lemma invCount_move_zero_front {L R : List ℕ} (hpos : ∀ x ∈ L, 0 < x) :
    invCount (L ++ 0 :: R) = L.length + invCount (0 :: (L ++ R)) := by
  have hcz : crossInv [0] (L ++ R) = 0 := by simp [crossInv]
  have h0L : invCount (0 :: (L ++ R)) = invCount (L ++ R) := by
    have : 0 :: (L ++ R) = [0] ++ (L ++ R) := rfl
    rw [this, invCount_append, hcz]; simp [invCount]
  rw [h0L, invCount_append, invCount_append]
  have h0R : invCount (0 :: R) = invCount R := by
    have : 0 :: R = [0] ++ R := rfl
    rw [this, invCount_append]; simp [invCount, crossInv]
  have hcr : crossInv L (0 :: R) = L.length + crossInv L R := by
    have : 0 :: R = [0] ++ R := rfl
    rw [this, crossInv_append_right, crossInv_singleton_right]
    have hcnt : L.countP (fun x => decide (0 < x)) = L.length :=
      List.countP_eq_length.mpr fun x hx => decide_eq_true (hpos x hx)
    rw [hcnt]
  rw [h0R, hcr]; omega

lemma crossInv_perm_right {l₁ l₂ l₂' : List ℕ} (hp : l₂.Perm l₂') :
    crossInv l₁ l₂ = crossInv l₁ l₂' := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih => simp only [crossInv, hp.countP_eq, ih]

lemma crossInv_perm_left {l₁ l₁' l₂ : List ℕ} (hp : l₁.Perm l₁') :
    crossInv l₁ l₂ = crossInv l₁' l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [crossInv, ih]
  | swap x y l => simp only [crossInv]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma map_reverse_flatten_perm {α : Type*} (ls : List (List α)) :
    (ls.map List.reverse).flatten.Perm ls.flatten := by
  induction ls with
  | nil => exact List.Perm.refl _
  | cons C Cs ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons]
    exact (List.reverse_perm C).append ih

lemma invCount_map_reverse_blocks (xs : List (List ℕ)) (hnd : xs.flatten.Nodup) :
    ((invCount (xs.map List.reverse).flatten : ℤ) + (invCount xs.flatten : ℤ)) ≡
      (((xs.map fun l => l.length.choose 2).sum : ℕ) : ℤ) [ZMOD 2] := by
  induction xs with
  | nil => simp [invCount, Int.ModEq]
  | cons B rest ih =>
    rw [List.flatten_cons] at hnd
    have hndB : B.Nodup := (List.nodup_append.mp hnd).1
    have hndR : rest.flatten.Nodup := (List.nodup_append.mp hnd).2.1
    have hih := ih hndR
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_cons, List.sum_cons,
        invCount_append, invCount_append]
    have hcr : crossInv B.reverse (rest.map List.reverse).flatten = crossInv B rest.flatten := by
      rw [crossInv_perm_left (List.reverse_perm B), crossInv_perm_right (map_reverse_flatten_perm rest)]
    rw [hcr]
    have hrev := invCount_reverse hndB
    rw [Int.ModEq] at hih ⊢
    omega

lemma runHSum_add_map_reverse (ls : List (List (Bool × ℕ)))
    (hblks : ∀ B ∈ ls, IsBlock B) :
    (ls.map (runHSum 0)).sum + ((ls.map List.reverse).map (runHSum 0)).sum =
      ((ls.map List.reverse).map fun B => (listU B).sum).sum := by
  induction ls with
  | nil => simp
  | cons B Bs ih =>
    have hB := hblks B List.mem_cons_self
    have hokB : runOk 0 B := runPos_imp_runOk 0 B hB.2.2
    have hih := ih fun C hC => hblks C (List.mem_cons_of_mem B hC)
    simp only [List.map_cons, List.sum_cons]
    have hadd := runHSum_add_reverse hokB
    have hsum_eq : (listU B.reverse).sum = (listV B).sum := by
      rw [listU_reverse, List.sum_reverse, sumU_eq_sumV hokB hB.2.1]
    omega

lemma move_zeros_to_front {pre mid post : List (List (Bool × ℕ))}
    (hpre : ∀ B ∈ pre, isUVEven B) (hmid : ∀ B ∈ mid, isVUEven B) (hpost : ∀ B ∈ post, isUVEven B)
    (hndU : (listU (pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten)).Nodup)
    (hndV : (listV (pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten)).Nodup) :
    let orig := pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten
    let mid_uv := mid.map List.reverse
    let base := [(false, 0), (true, 0)] ++ (pre ++ mid_uv ++ post).flatten
    (invCount (listU orig) + invCount (listV orig) + runHSum 0 orig) % 2 =
      (invCount (listU base) + invCount (listV base) + runHSum 0 base +
        (mid_uv.map fun B => (listU B).length + (listU B).sum).sum) % 2 := by
  intro orig mid_uv base
  have hU_orig : listU orig = listU pre.flatten ++ 0 :: (listU mid.flatten ++ listU post.flatten) := by
    simp [orig, listU, List.append_assoc]
  have hV_orig : listV orig = (listV pre.flatten ++ listV mid.flatten) ++ 0 :: listV post.flatten := by
    simp [orig, listV, List.append_assoc]
  have hU_base : listU base = 0 :: (listU pre.flatten ++ listU mid_uv.flatten ++ listU post.flatten) := by
    simp [base, listU, List.append_assoc]
  have hV_base : listV base = 0 :: (listV pre.flatten ++ listV mid_uv.flatten ++ listV post.flatten) := by
    simp [base, listV, List.append_assoc]
  have hpos_preU : ∀ x ∈ listU pre.flatten, 0 < x := by
    intro x hx
    rw [listU_flatten, List.mem_flatten] at hx
    obtain ⟨u, hu, hxu⟩ := hx; rw [List.mem_map] at hu; obtain ⟨B, hB, rfl⟩ := hu
    unfold listU at hxu; rw [List.mem_map] at hxu; obtain ⟨v, hv, rfl⟩ := hxu
    exact listU_pos_of_mem_even (hpre B hB).1 (hpre B hB).2.1 v (List.mem_filter.mp hv).1
  have hpos_preV : ∀ x ∈ listV pre.flatten, 0 < x := by
    intro x hx
    rw [listV_flatten, List.mem_flatten] at hx
    obtain ⟨u, hu, hxu⟩ := hx; rw [List.mem_map] at hu; obtain ⟨B, hB, rfl⟩ := hu
    unfold listV at hxu; rw [List.mem_map] at hxu; obtain ⟨v, hv, rfl⟩ := hxu
    exact listU_pos_of_mem_even (hpre B hB).1 (hpre B hB).2.1 v (List.mem_filter.mp hv).1
  have hpos_midV : ∀ x ∈ listV mid.flatten, 0 < x := by
    intro x hx
    rw [listV_flatten, List.mem_flatten] at hx
    obtain ⟨u, hu, hxu⟩ := hx; rw [List.mem_map] at hu; obtain ⟨B, hB, rfl⟩ := hu
    unfold listV at hxu; rw [List.mem_map] at hxu; obtain ⟨v, hv, rfl⟩ := hxu
    exact listU_pos_of_mem_even (hmid B hB).1 (hmid B hB).2.1 v (List.mem_filter.mp hv).1
  have hpos_premidV : ∀ x ∈ listV pre.flatten ++ listV mid.flatten, 0 < x := fun x hx => by
    rw [List.mem_append] at hx
    rcases hx with h | h
    · exact hpos_preV x h
    · exact hpos_midV x h
  have hmvU : invCount (listU orig) =
      (listU pre.flatten).length +
      invCount (0 :: (listU pre.flatten ++ listU mid.flatten ++ listU post.flatten)) := by
    rw [hU_orig, invCount_move_zero_front hpos_preU]
    simp [List.append_assoc]
  have hmvV : invCount (listV orig) =
      (listV pre.flatten).length + (listV mid.flatten).length +
      invCount (0 :: (listV pre.flatten ++ listV mid.flatten ++ listV post.flatten)) := by
    rw [hV_orig, invCount_move_zero_front hpos_premidV, List.length_append]
  have hmapU : ((mid.map listU).map List.reverse).flatten = listU mid_uv.flatten := by
    rw [listU_flatten]; congr 1; simp [mid_uv, List.map_map, Function.comp_def, listU_reverse]
  have hmapV : ((mid.map listV).map List.reverse).flatten = listV mid_uv.flatten := by
    rw [listV_flatten]; congr 1; simp [mid_uv, List.map_map, Function.comp_def, listV_reverse]
  have hperm_midU : (listU mid_uv.flatten).Perm (listU mid.flatten) := by
    rw [← hmapU, listU_flatten]
    exact map_reverse_flatten_perm (mid.map listU)
  have hperm_midV : (listV mid_uv.flatten).Perm (listV mid.flatten) := by
    rw [← hmapV, listV_flatten]
    exact map_reverse_flatten_perm (mid.map listV)
  have hdiff_ctx : ∀ (A X X' C : List ℕ), X'.Perm X →
      (invCount (0 :: (A ++ X' ++ C)) : ℤ) - (invCount (0 :: (A ++ X ++ C)) : ℤ) =
        (invCount X' : ℤ) - (invCount X : ℤ) := by
    intro A X X' C hp
    have h0 : ∀ L : List ℕ, invCount (0 :: L) = invCount L := fun L => by
      have : 0 :: L = [0] ++ L := rfl
      rw [this, invCount_append]; simp [invCount, crossInv]
    rw [h0, h0]
    simp only [List.append_assoc, invCount_append, crossInv_append_right,
      crossInv_perm_left hp, crossInv_perm_right hp]
    omega
  have hdU := hdiff_ctx (listU pre.flatten) (listU mid.flatten) (listU mid_uv.flatten)
    (listU post.flatten) hperm_midU
  have hdV := hdiff_ctx (listV pre.flatten) (listV mid.flatten) (listV mid_uv.flatten)
    (listV post.flatten) hperm_midV
  have hnd_midU : (mid.map listU).flatten.Nodup := by
    rw [← listU_flatten]
    rw [hU_orig] at hndU
    have h1 := (List.nodup_append.mp hndU).2.1
    rw [List.nodup_cons] at h1
    exact (List.nodup_append.mp h1.2).1
  have hnd_midV : (mid.map listV).flatten.Nodup := by
    rw [← listV_flatten]
    rw [hV_orig] at hndV
    have h1 := (List.nodup_append.mp hndV).1
    exact (List.nodup_append.mp h1).2.1
  have hrevU := invCount_map_reverse_blocks (mid.map listU) hnd_midU
  have hrevV := invCount_map_reverse_blocks (mid.map listV) hnd_midV
  rw [hmapU, ← listU_flatten] at hrevU
  rw [hmapV, ← listV_flatten] at hrevV
  have hlen_even : ∀ l : List (List (Bool × ℕ)), (∀ B ∈ l, IsBlock B ∧ B.length % 2 = 0) →
      (listU l.flatten).length = (listV l.flatten).length := by
    intro l hl; induction l with
    | nil => simp [listU, listV]
    | cons B Bs ih =>
      have hB := hl B List.mem_cons_self
      have h1 := (isAlt_last_and_lengths B hB.1.1 hB.1.2.1).2
      simp only [hB.2, ↓reduceIte] at h1
      rw [List.flatten_cons, listU_append, listV_append, List.length_append, List.length_append, h1,
          ih fun C hC => hl C (List.mem_cons_of_mem B hC)]
  have hpre_len : (listU pre.flatten).length = (listV pre.flatten).length :=
    hlen_even pre fun B hB => ⟨(hpre B hB).1, (hpre B hB).2.1⟩
  have hmid_ch : ((mid.map listU).map fun l => l.length.choose 2).sum =
      ((mid.map listV).map fun l => l.length.choose 2).sum := by
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun B hB => ?_
    have h1 := (isAlt_last_and_lengths B (hmid B hB).1.1 (hmid B hB).1.2.1).2
    simp only [(hmid B hB).2.1, ↓reduceIte] at h1
    simp [h1]
  have hok_pre : ∀ B ∈ pre, runOk 0 B := fun B hB => runPos_imp_runOk 0 B (hpre B hB).1.2.2
  have hok_mid : ∀ B ∈ mid, runOk 0 B := fun B hB => runPos_imp_runOk 0 B (hmid B hB).1.2.2
  have hok_miduv : ∀ B ∈ mid_uv, runOk 0 B := by
    intro B hB
    rw [List.mem_map] at hB
    obtain ⟨C, hC, rfl⟩ := hB
    exact runPos_imp_runOk 0 C.reverse (isBlock_reverse (hmid C hC).1).2.2
  have hok_post : ∀ B ∈ post, runOk 0 B := fun B hB => runPos_imp_runOk 0 B (hpost B hB).1.2.2
  have hH_orig : runHSum 0 orig =
      runHSum 0 pre.flatten + runHSum 0 mid.flatten + runHSum 0 post.flatten := by
    have h0U : runOk 0 [(false, 0)] := ⟨le_rfl, rfl⟩
    have h0V : runOk 0 [(true, 0)] := ⟨le_rfl, rfl⟩
    have h1 : runOk 0 pre.flatten := runOk_flatten hok_pre
    have h2 : runOk 0 mid.flatten := runOk_flatten hok_mid
    simp only [orig, List.append_assoc]
    rw [runHSum_append_of_zero h1, runHSum_append_of_zero h0U, runHSum_append_of_zero h2,
        runHSum_append_of_zero h0V]
    simp [runHSum]; omega
  have hH_base : runHSum 0 base =
      runHSum 0 pre.flatten + runHSum 0 mid_uv.flatten + runHSum 0 post.flatten := by
    have h00 : runOk 0 [(false, 0), (true, 0)] := ⟨le_rfl, le_rfl, rfl⟩
    have h1 : runOk 0 pre.flatten := runOk_flatten hok_pre
    have h2 : runOk 0 mid_uv.flatten := runOk_flatten hok_miduv
    simp only [base, List.flatten_append]
    rw [runHSum_append_of_zero h00, runHSum_append_of_zero (runOk_append_of_zero h1 h2),
        runHSum_append_of_zero h1]
    simp [runHSum]
  have hH_mid : runHSum 0 mid.flatten + runHSum 0 mid_uv.flatten =
      (mid_uv.map fun B => (listU B).sum).sum := by
    rw [runHSum_flatten hok_mid, runHSum_flatten hok_miduv]
    exact runHSum_add_map_reverse mid fun B hB => (hmid B hB).1
  have hmidV_len : (listV mid.flatten).length = (mid_uv.map fun B => (listU B).length).sum := by
    rw [← hlen_even mid (fun B hB => ⟨(hmid B hB).1, (hmid B hB).2.1⟩),
        listU_flatten, List.length_flatten]
    simp only [mid_uv, List.map_map]
    congr 1
    refine List.map_congr_left fun B _ => ?_
    simp [listU_reverse]
  have hsplit_sum : (mid_uv.map fun B => (listU B).length + (listU B).sum).sum =
      (mid_uv.map fun B => (listU B).length).sum + (mid_uv.map fun B => (listU B).sum).sum := by
    clear hH_mid hmidV_len
    induction mid_uv with
    | nil => simp
    | cons B Bs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [hmvU, hmvV, hH_orig, hH_base, hU_base, hV_base, hpre_len, hmidV_len, hsplit_sum]
  rw [hmid_ch] at hrevU
  have hrev_sum := hrevU.add hrevV
  rw [Int.ModEq] at hrev_sum
  omega


-- Module 2c: Odd prime-power even-block classification and global baseSign formula

lemma runWeightV_append_to {e m : ℕ} {B₁ B₂ : List (Bool × ℕ)} (h1 : runOkTo e B₁ m) :
    runWeightV e (B₁ ++ B₂) = runWeightV e B₁ * runWeightV m B₂ := by
  induction B₁ generalizing e with
  | nil => cases h1; simp [runWeightV]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    cases s with
    | false => simp only [List.cons_append, runWeightV, ih h1.2]
    | true => simp only [List.cons_append, runWeightV, ih h1.2]; ring

lemma runWeightV_reverse_to {e f : ℕ} {B : List (Bool × ℕ)} (hB : runOkTo e B f) :
    runWeightV f B.reverse = runWeightV e B := by
  induction B generalizing e with
  | nil => simp [runWeightV]
  | cons v vs ih =>
    rcases v with ⟨s, val⟩
    rw [List.reverse_cons, runWeightV_append_to (runOkTo_reverse hB.2), ih hB.2]
    have hle : e ≤ val := hB.1
    cases s with
    | false => simp [runWeightV]
    | true =>
      simp only [runWeightV, mul_one]
      have hsub : val - (val - e) = e := by omega
      rw [hsub, Nat.choose_symm hle, mul_comm]

lemma runWeightV_reverse {B : List (Bool × ℕ)} (hB : runOk 0 B) :
    runWeightV 0 B.reverse = runWeightV 0 B :=
  runWeightV_reverse_to ((runOkTo_iff_runOk 0 B).mpr hB)

-- Small helpers for IsAlt and runPos

lemma isAlt_replace_snd {s : Bool} {a b : ℕ} {t : List (Bool × ℕ)}
    (h : IsAlt ((s, a) :: t)) : IsAlt ((s, b) :: t) := by
  cases t with
  | nil => trivial
  | cons _ _ => exact h

lemma runPos_cons_of_ne_nil {e : ℕ} {v : Bool × ℕ} {t : List (Bool × ℕ)}
    (ht : t ≠ []) (h1 : e ≤ v.2) (h2 : 0 < v.2 - e) (h3 : runPos (v.2 - e) t) :
    runPos e (v :: t) := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons _ _ => exact ⟨h1, h2, h3⟩

-- Prime-power predicate and BlockShape constructors

def IsOddPP (p L : ℕ) : Prop := ∃ e : ℕ, 1 ≤ e ∧ L = p ^ e

lemma IsOddPP.ge_three {p L : ℕ} (hp : p.Prime) (hp_odd : Odd p) (h : IsOddPP p L) : 3 ≤ L := by
  obtain ⟨e, he, rfl⟩ := h
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    obtain ⟨m, hm⟩ := hp_odd
    omega
  calc 3 ≤ p := hp3
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he

lemma IsOddPP.odd {p L : ℕ} (hp_odd : Odd p) (h : IsOddPP p L) : Odd L := by
  obtain ⟨e, _, rfl⟩ := h
  exact hp_odd.pow

lemma IsOddPP.dvd {p L : ℕ} (h : IsOddPP p L) : p ∣ L := by
  obtain ⟨e, he, rfl⟩ := h
  exact dvd_pow_self p (by omega)

lemma IsOddPP.ne_sub_one {p u v : ℕ} (hp : p.Prime) (hu : IsOddPP p u) (hv : IsOddPP p v) :
    u ≠ v - 1 := by
  intro heq
  have hd1 : p ∣ u := hu.dvd
  have hd2 : p ∣ v := hv.dvd
  have hv1 : 1 ≤ v := by
    obtain ⟨e, _, rfl⟩ := hv; exact Nat.one_le_pow e p hp.pos
  have hd3 : p ∣ v - u := Nat.dvd_sub hd2 hd1
  have h1 : v - u = 1 := by omega
  rw [h1] at hd3
  exact hp.not_dvd_one hd3

def isoBlock (c : ℕ) : List (Bool × ℕ) := [(false, c), (true, c)]

def oneBlock (Ls : List ℕ) : List (Bool × ℕ) :=
  (false, 1) :: (Ls.flatMap fun L => [(true, L), (false, L)]) ++ [(true, 1)]

def bBlock (u v : ℕ) (Ls : List ℕ) : List (Bool × ℕ) :=
  [(false, u - 1), (true, u)] ++ (Ls.flatMap fun L => [(false, L), (true, L)]) ++
    [(false, v), (true, v - 1)]

inductive BlockShape
  | iso (c : ℕ)
  | one (Ls : List ℕ)
  | bb (u v : ℕ) (Ls : List ℕ)
  deriving DecidableEq

def BlockShape.toBlock : BlockShape → List (Bool × ℕ)
  | .iso c => isoBlock c
  | .one Ls => oneBlock Ls
  | .bb u v Ls => bBlock u v Ls

def BlockShape.valid (p : ℕ) : BlockShape → Prop
  | .iso c => 2 ≤ c
  | .one Ls => ∀ L ∈ Ls, IsOddPP p L
  | .bb u v Ls => IsOddPP p u ∧ IsOddPP p v ∧ ∀ L ∈ Ls, IsOddPP p L

def BlockShape.splits : BlockShape → List ℕ
  | .iso _ => []
  | .one Ls => Ls
  | .bb _ v Ls => Ls ++ [v]

def BlockShape.innerCount : BlockShape → ℕ
  | .iso _ => 0
  | .one Ls => Ls.length
  | .bb _ _ Ls => Ls.length

-- Properties of isoBlock, oneBlock, bBlock

lemma listU_oneBlock (Ls : List ℕ) : listU (oneBlock Ls) = 1 :: Ls := by
  unfold oneBlock
  rw [List.cons_append, listU]
  simp only [List.filter_cons, List.filter_append, List.filter_flatMap,
    Bool.not_false, Bool.not_true, ↓reduceIte, List.map_cons, List.map_append, List.map_flatMap,
    List.filter_nil, List.map_nil, List.append_nil]
  congr 1
  induction Ls with
  | nil => rfl
  | cons L rest ih => simp [ih]

lemma listV_oneBlock (Ls : List ℕ) : listV (oneBlock Ls) = Ls ++ [1] := by
  unfold oneBlock
  rw [List.cons_append, listV]
  simp only [List.filter_cons, List.filter_append, List.filter_flatMap,
    Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_append, List.map_flatMap,
    List.filter_nil, List.map_nil]
  congr 1
  induction Ls with
  | nil => rfl
  | cons L rest ih => simp [ih]

lemma listU_bBlock (u v : ℕ) (Ls : List ℕ) : listU (bBlock u v Ls) = (u - 1) :: (Ls ++ [v]) := by
  unfold bBlock
  rw [listU_append, listU_append]
  have hmid : listU (Ls.flatMap fun L => [(false, L), (true, L)]) = Ls := by
    induction Ls with
    | nil => rfl
    | cons L rest ih =>
      rw [List.flatMap_cons, listU_append, ih]
      simp [listU]
  rw [hmid]
  simp [listU]

lemma listV_bBlock (u v : ℕ) (Ls : List ℕ) : listV (bBlock u v Ls) = u :: (Ls ++ [v - 1]) := by
  unfold bBlock
  rw [listV_append, listV_append]
  have hmid : listV (Ls.flatMap fun L => [(false, L), (true, L)]) = Ls := by
    induction Ls with
    | nil => rfl
    | cons L rest ih =>
      rw [List.flatMap_cons, listV_append, ih]
      simp [listV]
  rw [hmid]
  simp [listV]

lemma listU_isoBlock (c : ℕ) : listU (isoBlock c) = [c] := by simp [isoBlock, listU]
lemma listV_isoBlock (c : ℕ) : listV (isoBlock c) = [c] := by simp [isoBlock, listV]

lemma isUVEven_isoBlock {c : ℕ} (hc : 1 ≤ c) : isUVEven (isoBlock c) := by
  refine ⟨⟨by simp [isoBlock], ⟨Bool.false_ne_true, trivial⟩, ?_⟩, by simp [isoBlock], by simp [isoBlock], rfl⟩
  exact ⟨Nat.zero_le c, by omega, by omega, by omega⟩

private lemma oneTail_props (Ls : List ℕ) (hLs : ∀ L ∈ Ls, 2 ≤ L) :
    let t := (Ls.flatMap fun L => [(true, L), (false, L)]) ++ [(true, 1)]
    IsAlt ((false, 1) :: t) ∧ t.length % 2 = 1 ∧ runPos 1 t ∧
    runWeight 1 t = Ls.prod ∧ runHSum 1 t = (Ls.map fun L => L - 1).sum := by
  induction Ls with
  | nil =>
    refine ⟨⟨Bool.false_ne_true, trivial⟩, rfl, ⟨le_rfl, rfl⟩, by simp [runWeight], by simp [runHSum]⟩
  | cons L rest ih =>
    have hL : 2 ≤ L := hLs L List.mem_cons_self
    have hih := ih fun x hx => hLs x (List.mem_cons_of_mem L hx)
    dsimp only at hih ⊢
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    have hsub1 : L - (L - 1) = 1 := by omega
    have ht_ne : (rest.flatMap fun L => [(true, L), (false, L)]) ++ [(true, 1)] ≠ [] := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Bool.false_ne_true, Bool.false_ne_true.symm, isAlt_replace_snd hih.1⟩
    · simp only [List.length_cons]; omega
    · refine runPos_cons_of_ne_nil (by simp) (by omega) (by omega) ?_
      refine runPos_cons_of_ne_nil ht_ne (by omega) (by omega) ?_
      rw [hsub1]; exact hih.2.2.1
    · simp only [runWeight, List.prod_cons]
      rw [hsub1, hih.2.2.2.1]
      have hch : L.choose (L - 1) = L := by
        rw [← Nat.choose_symm (by omega : L - 1 ≤ L), hsub1, Nat.choose_one_right]
      rw [hch]
    · simp only [runHSum, List.map_cons, List.sum_cons]
      rw [hsub1, hih.2.2.2.2]

lemma isUVEven_oneBlock {Ls : List ℕ} (hLs : ∀ L ∈ Ls, 2 ≤ L) : isUVEven (oneBlock Ls) := by
  have ht := oneTail_props Ls hLs
  dsimp only at ht
  unfold oneBlock
  rw [List.cons_append]
  refine ⟨⟨by simp, ht.1, ?_⟩, ?_, by simp, rfl⟩
  · exact runPos_cons_of_ne_nil (by simp) (Nat.zero_le 1) (by omega) ht.2.2.1
  · simp only [List.length_cons]; omega

lemma runWeight_oneBlock {Ls : List ℕ} (hLs : ∀ L ∈ Ls, 2 ≤ L) :
    runWeight 0 (oneBlock Ls) = Ls.prod := by
  have ht := oneTail_props Ls hLs
  dsimp only at ht
  unfold oneBlock
  rw [List.cons_append]
  simp only [runWeight, Nat.choose_zero_right, Nat.sub_zero, one_mul]
  exact ht.2.2.2.1

lemma runHSum_oneBlock {Ls : List ℕ} (hLs : ∀ L ∈ Ls, 2 ≤ L) :
    runHSum 0 (oneBlock Ls) = (Ls.map fun L => L - 1).sum := by
  have ht := oneTail_props Ls hLs
  dsimp only at ht
  unfold oneBlock
  rw [List.cons_append]
  simp only [runHSum, Nat.sub_zero]
  exact ht.2.2.2.2

private lemma bbTail_props (v : ℕ) (hv : 2 ≤ v) (Ls : List ℕ) (hLs : ∀ L ∈ Ls, 2 ≤ L) :
    let t := (Ls.flatMap fun L => [(false, L), (true, L)]) ++ [(false, v), (true, v - 1)]
    IsAlt ((true, 0) :: t) ∧ t.length % 2 = 0 ∧ runPos 1 t ∧
    runWeight 1 t = Ls.prod * v ∧ runHSum 1 t = Ls.length := by
  induction Ls with
  | nil =>
    dsimp only
    simp only [List.flatMap_nil, List.nil_append]
    refine ⟨⟨Bool.false_ne_true.symm, Bool.false_ne_true, trivial⟩, by simp,
      ⟨by omega, by omega, le_rfl, by omega⟩, ?_, ?_⟩
    · simp [runWeight, Nat.choose_one_right]
    · simp [runHSum]
  | cons L rest ih =>
    have hL : 2 ≤ L := hLs L List.mem_cons_self
    have hih := ih fun x hx => hLs x (List.mem_cons_of_mem L hx)
    dsimp only at hih ⊢
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    have hsub1 : L - (L - 1) = 1 := by omega
    have ht_ne : (rest.flatMap fun L => [(false, L), (true, L)]) ++ [(false, v), (true, v - 1)] ≠ [] := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Bool.false_ne_true.symm, Bool.false_ne_true, isAlt_replace_snd hih.1⟩
    · simp only [List.length_cons]; omega
    · refine runPos_cons_of_ne_nil (by simp) (by omega) (by omega) ?_
      refine runPos_cons_of_ne_nil ht_ne (by omega) (by omega) ?_
      rw [hsub1]; exact hih.2.2.1
    · simp only [runWeight, List.prod_cons, Nat.choose_one_right]
      rw [hsub1, hih.2.2.2.1]; ring
    · simp only [runHSum, List.length_cons]
      rw [hsub1, hih.2.2.2.2]; omega

lemma isUVEven_bBlock {u v : ℕ} {Ls : List ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hLs : ∀ L ∈ Ls, 2 ≤ L) : isUVEven (bBlock u v Ls) := by
  have ht := bbTail_props v hv Ls hLs
  dsimp only at ht
  unfold bBlock
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hsub : u - (u - 1) = 1 := by omega
  have ht_ne : (Ls.flatMap fun L => [(false, L), (true, L)]) ++ [(false, v), (true, v - 1)] ≠ [] := by simp
  refine ⟨⟨by simp, ⟨Bool.false_ne_true, isAlt_replace_snd ht.1⟩, ?_⟩, ?_, by simp, rfl⟩
  · refine runPos_cons_of_ne_nil (by simp) (Nat.zero_le _) (by omega) ?_
    refine runPos_cons_of_ne_nil ht_ne (by omega) (by omega) ?_
    rw [Nat.sub_zero, hsub]; exact ht.2.2.1
  · simp only [List.length_cons]; omega

lemma runWeight_bBlock {u v : ℕ} {Ls : List ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hLs : ∀ L ∈ Ls, 2 ≤ L) : runWeight 0 (bBlock u v Ls) = Ls.prod * v := by
  have ht := bbTail_props v hv Ls hLs
  dsimp only at ht
  unfold bBlock
  simp only [List.append_assoc, List.cons_append, List.nil_append, runWeight,
    Nat.choose_zero_right, Nat.sub_zero, one_mul]
  rw [show u - (u - 1) = 1 by omega]
  exact ht.2.2.2.1

lemma runHSum_bBlock {u v : ℕ} {Ls : List ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hLs : ∀ L ∈ Ls, 2 ≤ L) : runHSum 0 (bBlock u v Ls) = 1 + Ls.length := by
  have ht := bbTail_props v hv Ls hLs
  dsimp only at ht
  unfold bBlock
  simp only [List.append_assoc, List.cons_append, List.nil_append, runHSum, Nat.sub_zero]
  rw [show u - (u - 1) = 1 by omega, ht.2.2.2.2]

lemma isUVEven_of_shape {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {s : BlockShape}
    (hs : s.valid p) : isUVEven s.toBlock := by
  cases s with
  | iso c => exact isUVEven_isoBlock (by dsimp [BlockShape.valid] at hs; omega)
  | one Ls => exact isUVEven_oneBlock fun L hL => by have := (hs L hL).ge_three hp hp_odd; omega
  | bb u v Ls =>
    exact isUVEven_bBlock (by have := hs.1.ge_three hp hp_odd; omega)
      (by have := hs.2.1.ge_three hp hp_odd; omega)
      (fun L hL => by have := (hs.2.2 L hL).ge_three hp hp_odd; omega)

lemma runWeight_of_shape {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {s : BlockShape}
    (hs : s.valid p) : runWeight 0 s.toBlock = s.splits.prod := by
  cases s with
  | iso c => simp [BlockShape.toBlock, BlockShape.splits, isoBlock, runWeight]
  | one Ls =>
    exact runWeight_oneBlock fun L hL => by have := (hs L hL).ge_three hp hp_odd; omega
  | bb u v Ls =>
    simp only [BlockShape.toBlock, BlockShape.splits, List.prod_append, List.prod_singleton]
    exact runWeight_bBlock (by have := hs.1.ge_three hp hp_odd; omega)
      (by have := hs.2.1.ge_three hp hp_odd; omega)
      (fun L hL => by have := (hs.2.2 L hL).ge_three hp hp_odd; omega)

lemma runHSum_mod_two_of_shape {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {s : BlockShape}
    (hs : s.valid p) :
    runHSum 0 s.toBlock % 2 = match s with
      | .iso _ => 0
      | .one _ => 0
      | .bb _ _ Ls => (1 + Ls.length) % 2 := by
  cases s with
  | iso c => simp [BlockShape.toBlock, isoBlock, runHSum]
  | one Ls =>
    rw [BlockShape.toBlock, runHSum_oneBlock fun L hL => by have := (hs L hL).ge_three hp hp_odd; omega]
    have hev : ∀ l : List ℕ, (∀ L ∈ l, Odd L) → (l.map fun L => L - 1).sum % 2 = 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons x xs ih =>
        have hx := hl x List.mem_cons_self
        have hih := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
        obtain ⟨k, hkx⟩ := hx
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hev Ls fun L hL => (hs L hL).odd hp_odd
  | bb u v Ls =>
    rw [BlockShape.toBlock,
      runHSum_bBlock (by have := hs.1.ge_three hp hp_odd; omega)
        (by have := hs.2.1.ge_three hp hp_odd; omega)
        (fun L hL => by have := (hs.2.2 L hL).ge_three hp hp_odd; omega)]

lemma slotParity_oneBlock {p : ℕ} (hp_odd : Odd p) {Ls : List ℕ} (hLs : ∀ L ∈ Ls, IsOddPP p L) :
    ((listU (oneBlock Ls)).length + (listU (oneBlock Ls)).sum) % 2 = 0 := by
  rw [listU_oneBlock]
  have hodd_sum : ∀ l : List ℕ, (∀ L ∈ l, Odd L) → (l.length + l.sum) % 2 = 0 := by
    intro l hl; induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨k, hkx⟩ := hl x List.mem_cons_self
      have hih := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
      simp only [List.length_cons, List.sum_cons]; omega
  exact hodd_sum (1 :: Ls) fun x hx => by
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact odd_one
    · exact (hLs x hx).odd hp_odd

lemma slotParity_bBlock {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {u v : ℕ} {Ls : List ℕ}
    (hu : IsOddPP p u) (hv : IsOddPP p v) (hLs : ∀ L ∈ Ls, IsOddPP p L) :
    ((listU (bBlock u v Ls)).length + (listU (bBlock u v Ls)).sum) % 2 = 1 := by
  rw [listU_bBlock]
  have hodd_sum : ∀ l : List ℕ, (∀ L ∈ l, Odd L) → (l.length + l.sum) % 2 = 0 := by
    intro l hl; induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨k, hkx⟩ := hl x List.mem_cons_self
      have hih := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
      simp only [List.length_cons, List.sum_cons]; omega
  have h1 := hodd_sum (Ls ++ [v]) fun x hx => by
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact (hLs x hx).odd hp_odd
    · exact hv.odd hp_odd
  obtain ⟨ku, hku⟩ := hu.odd hp_odd
  have hu3 := hu.ge_three hp hp_odd
  simp only [List.length_cons, List.sum_cons]
  omega

lemma slotParity_isoBlock_even {c : ℕ} (hc : Even c) :
    ((listU (isoBlock c)).length + (listU (isoBlock c)).sum) % 2 = 1 := by
  rw [listU_isoBlock]
  obtain ⟨k, rfl⟩ := hc
  simp; omega

-- Classification of every isUVEven block for odd prime p

private lemma classify_oneTail {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    ∀ (m : ℕ) (tail : List (Bool × ℕ)), tail.length ≤ m →
      tail ≠ [] → IsAlt tail → tail.length % 2 = 1 →
      (∀ h : tail ≠ [], (tail.head h).1 = true) →
      runPos 1 tail → runWeight 1 tail ∣ p ^ k → runWeightV 1 tail ∣ p ^ k →
      ∃ Ls : List ℕ, (∀ L ∈ Ls, IsOddPP p L) ∧
        tail = (Ls.flatMap fun L => [(true, L), (false, L)]) ++ [(true, 1)]
  | 0, tail, hlen, hne, _, _, _, _, _, _ => by
    have : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact (hne this).elim
  | m + 1, tail, hlen, hne, halt, hodd, hhd, hrp, hwU, hwV => by
    rcases tail with _ | ⟨⟨s1, v1⟩, rest⟩
    · exact (hne rfl).elim
    · have hs1 : s1 = true := hhd (by simp)
      subst hs1
      cases rest with
      | nil =>
        have hv1 : v1 = 1 := by have := hrp.1; have := hrp.2; omega
        subst hv1
        exact ⟨[], by simp, rfl⟩
      | cons x2 rest2 =>
        rcases x2 with ⟨s2, u2⟩
        have hs2 : s2 = false := by
          have := halt.1; cases s2 <;> simp_all
        subst hs2
        cases rest2 with
        | nil => simp at hodd
        | cons x3 rest3 =>
          obtain ⟨hv1_ge, hv1_pos, hu2_ge, hu2_pos, hrp3⟩ := hrp
          have hdvd_v1 : v1.choose (v1 - 1) ∣ p ^ k :=
            dvd_trans (dvd_mul_right _ _) hwV
          have hv1_pp := primePow_dvd_choose_imp hp (by omega) (by omega) hdvd_v1
          have hpp_v1 : IsOddPP p v1 := hv1_pp.2.2
          have hv1_ge3 : 3 ≤ v1 := hpp_v1.ge_three hp hp_odd
          have hdvd_u2 : u2.choose (v1 - 1) ∣ p ^ k := by
            simp only [runWeight] at hwU
            exact dvd_trans (dvd_mul_right _ _) hwU
          have hu2_pp := primePow_dvd_choose_imp hp (by omega) (by omega) hdvd_u2
          have hu2_eq : u2 = v1 := by rcases hu2_pp.1 with h1 | h2 <;> omega
          have hsub1 : u2 - (v1 - 1) = 1 := by omega
          have hwU3 : runWeight 1 (x3 :: rest3) ∣ p ^ k := by
            simp only [runWeight] at hwU
            rw [hsub1] at hwU
            exact dvd_trans (dvd_mul_left _ _) hwU
          have hwV3 : runWeightV 1 (x3 :: rest3) ∣ p ^ k := by
            simp only [runWeightV] at hwV
            rw [hsub1] at hwV
            exact dvd_trans (dvd_mul_left _ _) hwV
          have hx3_fst : x3.1 = true := by
            have := halt.2.1; cases h : x3.1 <;> simp_all
          have hrp3' : runPos 1 (x3 :: rest3) := by rwa [hsub1] at hrp3
          obtain ⟨Ls', hLs', htail'⟩ := classify_oneTail hp hp_odd m (x3 :: rest3)
            (by simp at hlen ⊢; omega) (by simp) halt.2.2 (by simp at hodd ⊢; omega)
            (fun _ => hx3_fst) hrp3' hwU3 hwV3
          refine ⟨v1 :: Ls', ?_, ?_⟩
          · intro L hL
            rw [List.mem_cons] at hL
            rcases hL with rfl | hL
            · exact hpp_v1
            · exact hLs' L hL
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            rw [hu2_eq, ← htail']

private lemma classify_bbTail {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    ∀ (m : ℕ) (tail : List (Bool × ℕ)), tail.length ≤ m →
      tail ≠ [] → IsAlt tail → tail.length % 2 = 0 →
      (∀ h : tail ≠ [], (tail.head h).1 = false) →
      runPos 1 tail → runWeight 1 tail ∣ p ^ k → runWeightV 1 tail ∣ p ^ k →
      ∃ (v : ℕ) (Ls : List ℕ), IsOddPP p v ∧ (∀ L ∈ Ls, IsOddPP p L) ∧
        tail = (Ls.flatMap fun L => [(false, L), (true, L)]) ++ [(false, v), (true, v - 1)]
  | 0, tail, hlen, hne, _, _, _, _, _, _ => by
    have : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact (hne this).elim
  | m + 1, tail, hlen, hne, halt, heven, hhd, hrp, hwU, hwV => by
    rcases tail with _ | ⟨⟨s1, u1⟩, rest⟩
    · exact (hne rfl).elim
    · have hs1 : s1 = false := hhd (by simp)
      subst hs1
      cases rest with
      | nil => simp at heven
      | cons x2 rest2 =>
        rcases x2 with ⟨s2, v1⟩
        have hs2 : s2 = true := by
          have := halt.1; cases s2 <;> simp_all
        subst hs2
        cases rest2 with
        | nil =>
          obtain ⟨hu1_ge, hu1_pos, hv1_ge, hv1_zero⟩ := hrp
          have hdvd_u1 : u1.choose 1 ∣ p ^ k := by
            simp only [runWeight] at hwU
            exact dvd_trans (dvd_mul_right _ _) hwU
          have hu1_pp := primePow_dvd_choose_imp hp (by omega) (by omega) hdvd_u1
          have hv1_eq : v1 = u1 - 1 := by omega
          exact ⟨u1, [], hu1_pp.2.2, by simp, by simp [hv1_eq]⟩
        | cons x3 rest3 =>
          obtain ⟨hu1_ge, hu1_pos, hv1_ge, hv1_pos, hrp3⟩ := hrp
          have hdvd_u1 : u1.choose 1 ∣ p ^ k := by
            simp only [runWeight] at hwU
            exact dvd_trans (dvd_mul_right _ _) hwU
          have hu1_pp := primePow_dvd_choose_imp hp (by omega) (by omega) hdvd_u1
          have hpp_u1 : IsOddPP p u1 := hu1_pp.2.2
          have hu1_ge3 : 3 ≤ u1 := hpp_u1.ge_three hp hp_odd
          have hdvd_v1 : v1.choose (v1 - (u1 - 1)) ∣ p ^ k := by
            simp only [runWeightV] at hwV
            exact dvd_trans (dvd_mul_right _ _) hwV
          have hv1_pp := primePow_dvd_choose_imp hp (by omega) (by omega) hdvd_v1
          have hv1_eq : v1 = u1 := by rcases hv1_pp.1 with h1 | h2 <;> omega
          have hsub1 : v1 - (u1 - 1) = 1 := by omega
          have hwU3 : runWeight 1 (x3 :: rest3) ∣ p ^ k := by
            simp only [runWeight] at hwU
            rw [hsub1] at hwU
            exact dvd_trans (dvd_mul_left _ _) hwU
          have hwV3 : runWeightV 1 (x3 :: rest3) ∣ p ^ k := by
            simp only [runWeightV] at hwV
            rw [hsub1] at hwV
            exact dvd_trans (dvd_mul_left _ _) hwV
          have hx3_fst : x3.1 = false := by
            have := halt.2.1; cases h : x3.1 <;> simp_all
          have hrp3' : runPos 1 (x3 :: rest3) := by rwa [hsub1] at hrp3
          obtain ⟨v, Ls', hv_pp, hLs', htail'⟩ := classify_bbTail hp hp_odd m (x3 :: rest3)
            (by simp at hlen ⊢; omega) (by simp) halt.2.2 (by simp at heven ⊢; omega)
            (fun _ => hx3_fst) hrp3' hwU3 hwV3
          refine ⟨v, u1 :: Ls', hv_pp, ?_, ?_⟩
          · intro L hL
            rw [List.mem_cons] at hL
            rcases hL with rfl | hL
            · exact hpp_u1
            · exact hLs' L hL
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            rw [hv1_eq, ← htail']

lemma even_block_classify_oddPP {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {B : List (Bool × ℕ)} (hB : isUVEven B)
    (hwU : runWeight 0 B ∣ p ^ k) (hwV : runWeightV 0 B ∣ p ^ k) :
    ∃ s : BlockShape, s.valid p ∧ B = s.toBlock := by
  obtain ⟨⟨hne, halt, hrp⟩, heven, _, hhd⟩ := hB
  rcases B with _ | ⟨⟨s1, u1⟩, rest⟩
  · exact (hne rfl).elim
  · have hs1 : s1 = false := hhd
    subst hs1
    cases rest with
    | nil => simp at heven
    | cons x2 rest2 =>
      rcases x2 with ⟨s2, v1⟩
      have hs2 : s2 = true := by have := halt.1; cases s2 <;> simp_all
      subst hs2
      cases rest2 with
      | nil =>
        obtain ⟨_, hu1_pos, hv1_ge, hv1_zero⟩ := hrp
        have hv1_eq : v1 = u1 := by omega
        by_cases h1 : u1 = 1
        · exact ⟨.one [], by simp [BlockShape.valid], by simp [BlockShape.toBlock, oneBlock, h1, hv1_eq]⟩
        · exact ⟨.iso u1, by dsimp [BlockShape.valid]; omega, by simp [BlockShape.toBlock, isoBlock, hv1_eq]⟩
      | cons x3 rest3 =>
        obtain ⟨_, hu1_pos, hv1_ge, hv1_pos, hrp3⟩ := hrp
        simp only [Nat.sub_zero] at hu1_pos hv1_ge hv1_pos hrp3
        have hdvd_v1 : v1.choose (v1 - u1) ∣ p ^ k := by
          simp only [runWeightV, Nat.sub_zero] at hwV
          exact dvd_trans (dvd_mul_right _ _) hwV
        have hv1_pp := primePow_dvd_choose_imp hp (by omega) (by omega) hdvd_v1
        have hpp_v1 : IsOddPP p v1 := hv1_pp.2.2
        have hv1_ge3 : 3 ≤ v1 := hpp_v1.ge_three hp hp_odd
        rcases hv1_pp.1 with heq1 | heq2
        · have hu1_eq : u1 = v1 - 1 := by omega
          have hrem1 : v1 - u1 = 1 := heq1
          have hwU3 : runWeight 1 (x3 :: rest3) ∣ p ^ k := by
            simp only [runWeight, Nat.choose_zero_right, Nat.sub_zero, one_mul] at hwU
            rwa [hrem1] at hwU
          have hwV3 : runWeightV 1 (x3 :: rest3) ∣ p ^ k := by
            simp only [runWeightV, Nat.sub_zero] at hwV
            rw [hrem1] at hwV
            exact dvd_trans (dvd_mul_left _ _) hwV
          have hx3_fst : x3.1 = false := by
            have := halt.2.1; cases h : x3.1 <;> simp_all
          have hrp3' : runPos 1 (x3 :: rest3) := by rwa [hrem1] at hrp3
          obtain ⟨v, Ls, hv_pp, hLs, htail⟩ := classify_bbTail hp hp_odd (x3 :: rest3).length
            (x3 :: rest3) le_rfl (by simp) halt.2.2 (by simp at heven ⊢; omega)
            (fun _ => hx3_fst) hrp3' hwU3 hwV3
          refine ⟨.bb v1 v Ls, ⟨hpp_v1, hv_pp, hLs⟩, ?_⟩
          simp only [BlockShape.toBlock, bBlock, List.append_assoc, List.cons_append, List.nil_append]
          rw [hu1_eq, ← htail]
        · have hu1_eq : u1 = 1 := by omega
          subst hu1_eq
          have hwU2 : runWeight 1 ((true, v1) :: x3 :: rest3) ∣ p ^ k := by
            simpa [runWeight] using hwU
          have hwV2 : runWeightV 1 ((true, v1) :: x3 :: rest3) ∣ p ^ k := by
            simpa [runWeightV] using hwV
          have hrp2 : runPos 1 ((true, v1) :: x3 :: rest3) := ⟨hv1_ge, hv1_pos, hrp3⟩
          obtain ⟨Ls, hLs, htail⟩ := classify_oneTail hp hp_odd ((true, v1) :: x3 :: rest3).length
            ((true, v1) :: x3 :: rest3) le_rfl (by simp) halt.2 (by simp at heven ⊢; omega)
            (fun _ => rfl) hrp2 hwU2 hwV2
          refine ⟨.one Ls, hLs, ?_⟩
          simp only [BlockShape.toBlock, oneBlock, List.cons_append]
          rw [← htail]

-- Permutation sign machinery for even_blocks_baseSign

def swapFin (n u v : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  if hu : u < n + 1 then
    if hv : v < n + 1 then Equiv.swap ⟨u, hu⟩ ⟨v, hv⟩ else 1
  else 1

lemma swapFin_apply_left {n u v : ℕ} (hu : u < n + 1) (hv : v < n + 1) :
    swapFin n u v ⟨u, hu⟩ = ⟨v, hv⟩ := by
  simp [swapFin, hu, hv]

lemma swapFin_apply_right {n u v : ℕ} (hu : u < n + 1) (hv : v < n + 1) :
    swapFin n u v ⟨v, hv⟩ = ⟨u, hu⟩ := by
  simp [swapFin, hu, hv]

lemma swapFin_apply_of_ne {n u v : ℕ} {x : Fin (n + 1)} (h1 : x.val ≠ u) (h2 : x.val ≠ v) :
    swapFin n u v x = x := by
  unfold swapFin
  split_ifs with hu hv
  · exact Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
      (fun h => h2 (congrArg Fin.val h))
  · rfl
  · rfl

lemma swapFin_sign {n u v : ℕ} (hu : u < n + 1) (hv : v < n + 1) (hne : u ≠ v) :
    ((swapFin n u v).sign : ℤ) = -1 := by
  simp only [swapFin, hu, hv, ↓reduceDIte]
  rw [Equiv.Perm.sign_swap (fun h => hne (congrArg Fin.val h))]
  rfl

def cycleFin (n : ℕ) (x : ℕ) : List ℕ → Equiv.Perm (Fin (n + 1))
  | [] => 1
  | y :: ys => swapFin n x y * cycleFin n y ys

lemma cycleFin_sign {n : ℕ} : ∀ (x : ℕ) (Ls : List ℕ),
    (x :: Ls).Nodup → (∀ z ∈ x :: Ls, z < n + 1) →
    ((cycleFin n x Ls).sign : ℤ) = (-1 : ℤ) ^ Ls.length
  | _, [], _, _ => by simp [cycleFin]
  | x, y :: ys, hnd, hlt => by
    rw [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun h => hnd.1 (h ▸ List.mem_cons_self)
    have hx : x < n + 1 := hlt x List.mem_cons_self
    have hy : y < n + 1 := hlt y (List.mem_cons_of_mem x List.mem_cons_self)
    have hih := cycleFin_sign y ys hnd.2 fun z hz => hlt z (List.mem_cons_of_mem x hz)
    simp only [cycleFin, map_mul, Units.val_mul, swapFin_sign hx hy hxy, hih, List.length_cons,
      pow_succ]
    ring

lemma cycleFin_apply_of_not_mem {n : ℕ} : ∀ (x : ℕ) (Ls : List ℕ) (k : Fin (n + 1)),
    k.val ∉ x :: Ls → cycleFin n x Ls k = k
  | _, [], _, _ => rfl
  | x, y :: ys, k, hk => by
    have hkx : k.val ≠ x := fun h => hk (h ▸ List.mem_cons_self)
    have hky : k.val ≠ y := fun h => hk (List.mem_cons_of_mem x (h ▸ List.mem_cons_self))
    have hkys : k.val ∉ y :: ys := fun h => hk (List.mem_cons_of_mem x h)
    simp only [cycleFin, Equiv.Perm.mul_apply, cycleFin_apply_of_not_mem y ys k hkys]
    exact swapFin_apply_of_ne hkx hky

private lemma zip_append_last_replace : ∀ (l : List ℕ) (u v w a : ℕ), v ∉ l →
    (a, v) ∈ (u :: l).zip (l ++ [v]) → (a, w) ∈ (u :: l).zip (l ++ [w])
  | [], u, v, w, a, _, h => by
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      Prod.mk.injEq, and_true] at h ⊢
    exact h
  | t :: ts, u, v, w, a, hv, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨_, htv⟩ | h
    · exact (hv (htv ▸ List.mem_cons_self)).elim
    · exact Or.inr (zip_append_last_replace ts t v w a (fun hm => hv (List.mem_cons_of_mem t hm)) h)

private lemma zip_append_other_replace : ∀ (l : List ℕ) (u v w a b : ℕ), b ≠ v →
    (a, b) ∈ (u :: l).zip (l ++ [v]) → (a, b) ∈ (u :: l).zip (l ++ [w])
  | [], u, v, _, a, b, hne, h => by
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      Prod.mk.injEq] at h
    exact (hne h.2).elim
  | t :: ts, u, v, w, a, b, hne, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (zip_append_other_replace ts t v w a b hne h)

private lemma zip_rot_split : ∀ (ys : List ℕ) (y x a b : ℕ),
    (y :: ys).Nodup → x ∉ y :: ys →
    (a, b) ∈ (y :: ys).zip (ys ++ [x]) →
    (b = x ∧ (a, y) ∈ (y :: ys).zip (ys ++ [y])) ∨
    (b ≠ x ∧ b ≠ y ∧ (a, b) ∈ (y :: ys).zip (ys ++ [y]))
  | [], y, x, a, b, _, _, hm => by
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact Or.inl ⟨rfl, by simp⟩
  | z :: zs, y, x, a, b, hnd, hx, hm => by
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨ha_eq, hb_eq⟩ | hm
    · refine Or.inr ⟨fun h => hx (List.mem_cons_of_mem y (hb_eq ▸ h ▸ List.mem_cons_self)),
        fun h => hnd.1 (hb_eq ▸ h ▸ List.mem_cons_self), ?_⟩
      simp [ha_eq, hb_eq]
    · have hx' : x ∉ z :: zs := fun h => hx (List.mem_cons_of_mem y h)
      have hih := zip_rot_split zs z x a b hnd.2 hx' hm
      rcases hih with ⟨rfl, hpair⟩ | ⟨hbx, hbz, hpair⟩
      · left
        refine ⟨rfl, ?_⟩
        simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
        have hz_not : z ∉ zs := (List.nodup_cons.mp hnd.2).1
        exact Or.inr (zip_append_last_replace zs z z y a hz_not hpair)
      · right
        have hmem_zs : b ∈ zs := by
          have h2 : b ∈ (zs ++ [z]) := (List.of_mem_zip hpair).2
          rw [List.mem_append, List.mem_singleton] at h2
          rcases h2 with h2 | rfl
          · exact h2
          · exact (hbz rfl).elim
        have hby : b ≠ y := fun h => hnd.1 (List.mem_cons_of_mem z (h ▸ hmem_zs))
        refine ⟨hbx, hby, ?_⟩
        simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
        exact Or.inr (zip_append_other_replace zs z z y a b hbz hpair)

lemma cycleFin_apply_zip {n : ℕ} : ∀ (x : ℕ) (Ls : List ℕ),
    (x :: Ls).Nodup → (∀ z ∈ x :: Ls, z < n + 1) →
    ∀ a b : ℕ, (a, b) ∈ (x :: Ls).zip (Ls ++ [x]) →
      ∀ ha : a < n + 1, (cycleFin n x Ls ⟨a, ha⟩).val = b
  | x, [], _, _, a, b, hmem, ha => by
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    rfl
  | x, y :: ys, hnd, hlt, a, b, hmem, ha => by
    rw [List.nodup_cons] at hnd
    have hx : x < n + 1 := hlt x List.mem_cons_self
    have hy : y < n + 1 := hlt y (List.mem_cons_of_mem x List.mem_cons_self)
    have hih := cycleFin_apply_zip y ys hnd.2 fun z hz => hlt z (List.mem_cons_of_mem x hz)
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
    simp only [cycleFin, Equiv.Perm.mul_apply]
    rcases hmem with ⟨ha_eq, hb_eq⟩ | hmem
    · have ha' : (⟨a, ha⟩ : Fin (n + 1)) = ⟨x, hx⟩ := Fin.ext ha_eq
      rw [ha', cycleFin_apply_of_not_mem y ys ⟨x, hx⟩ hnd.1, swapFin_apply_left hx hy, hb_eq]
    · rcases zip_rot_split ys y x a b hnd.2 hnd.1 hmem with ⟨rfl, hpair⟩ | ⟨hbx, hby, hpair⟩
      · have h1 : cycleFin n y ys ⟨a, ha⟩ = ⟨y, hy⟩ := Fin.ext (hih a y hpair ha)
        rw [h1, swapFin_apply_right hx hy]
      · have h1 : (cycleFin n y ys ⟨a, ha⟩).val = b := hih a b hpair ha
        rw [swapFin_apply_of_ne (by omega) (by omega), h1]

def permOfShape (n : ℕ) : BlockShape → Equiv.Perm (Fin (n + 1))
  | .iso _ => 1
  | .one Ls => cycleFin n 1 Ls
  | .bb u _ _ => swapFin n (u - 1) u

lemma list_prod_apply_of_fix {α : Type*} (ps : List (Equiv.Perm α)) (x : α)
    (h : ∀ p ∈ ps, p x = x) : ps.prod x = x := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, ih fun q hq => h q (List.mem_cons_of_mem p hq),
        h p List.mem_cons_self]

lemma list_prod_apply_of_unique {α : Type*} (l₁ l₂ : List (Equiv.Perm α)) (p : Equiv.Perm α) (x : α)
    (h1 : ∀ q ∈ l₁, q (p x) = p x) (h2 : ∀ q ∈ l₂, q x = x) :
    (l₁ ++ p :: l₂).prod x = p x := by
  rw [List.prod_append, List.prod_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      list_prod_apply_of_fix l₂ x h2, list_prod_apply_of_fix l₁ (p x) h1]

lemma list_prod_sign {N : ℕ} (ps : List (Equiv.Perm (Fin N))) :
    ((ps.prod).sign : ℤ) = (ps.map fun p => (p.sign : ℤ)).prod := by
  induction ps with
  | nil => simp
  | cons p qs ih => simp [List.prod_cons, ih]

lemma zip_append_of_eq_length {α β : Type*} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h : l₁.length = r₁.length) :
    (l₁ ++ l₂).zip (r₁ ++ r₂) = l₁.zip r₁ ++ l₂.zip r₂ := by
  induction l₁ generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases r₁ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.zip_cons_cons, ih h]

lemma listU_length_eq_listV_shape (s : BlockShape) :
    (listU s.toBlock).length = (listV s.toBlock).length := by
  cases s with
  | iso c => simp [BlockShape.toBlock, listU_isoBlock, listV_isoBlock]
  | one Ls => simp [BlockShape.toBlock, listU_oneBlock, listV_oneBlock]
  | bb u v Ls => simp [BlockShape.toBlock, listU_bBlock, listV_bBlock]

lemma mem_listU_base_of_shape {shapes : List BlockShape} {s : BlockShape} {x : ℕ}
    (hs : s ∈ shapes) (hx : x ∈ listU s.toBlock) :
    x ∈ listU ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten) := by
  rw [listU_append, listU_flatten]
  refine List.mem_append_right _ (List.mem_flatten.mpr ?_)
  exact ⟨listU s.toBlock, List.mem_map.mpr ⟨s.toBlock, List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩, hx⟩

lemma mem_listV_base_of_shape {shapes : List BlockShape} {s : BlockShape} {x : ℕ}
    (hs : s ∈ shapes) (hx : x ∈ listV s.toBlock) :
    x ∈ listV ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten) := by
  rw [listV_append, listV_flatten]
  refine List.mem_append_right _ (List.mem_flatten.mpr ?_)
  exact ⟨listV s.toBlock, List.mem_map.mpr ⟨s.toBlock, List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩, hx⟩

lemma mem_append_of_eq_append_ne_len {α : Type*} {l₁ l₂ l₁' l₂' : List α} {a b : α}
    (hcat : l₁' ++ a :: l₂' = l₁ ++ b :: l₂) (hne : l₁'.length ≠ l₁.length) :
    a ∈ l₁ ++ l₂ := by
  rw [List.mem_append]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hget : (l₁' ++ a :: l₂')[l₁'.length]'(by simp) =
        (l₁ ++ b :: l₂)[l₁'.length]'(by rw [← hcat]; simp) := by simp [hcat]
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
      List.getElem_append_left hlt] at hget
    rw [hget]; exact List.getElem_mem hlt
  · right
    have hidx : l₁'.length - (l₁.length + 1) < l₂.length := by
      have hlen := congrArg List.length hcat; simp at hlen; omega
    have hget : (l₁' ++ a :: l₂')[l₁'.length]'(by simp) =
        (l₁ ++ b :: l₂)[l₁'.length]'(by rw [← hcat]; simp) := by simp [hcat]
    have hr : (l₁ ++ b :: l₂)[l₁'.length]'(by rw [← hcat]; simp) =
        l₂[l₁'.length - (l₁.length + 1)]'hidx := by
      rw [List.getElem_append_right (by omega)]
      have hsub : l₁'.length - l₁.length = (l₁'.length - (l₁.length + 1)) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hget
    rw [hget, hr]; exact List.getElem_mem hidx

lemma mem_zip_base_imp_shape (shapes : List BlockShape) (u v : ℕ)
    (hm : (u, v) ∈ (listU ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten)).zip
        (listV ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten))) :
    (u = 0 ∧ v = 0) ∨ ∃ l₁ s l₂, shapes = l₁ ++ s :: l₂ ∧
      (u, v) ∈ (listU s.toBlock).zip (listV s.toBlock) := by
  have h0U : listU ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten) =
      0 :: listU (shapes.map BlockShape.toBlock).flatten := by simp [listU]
  have h0V : listV ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten) =
      0 :: listV (shapes.map BlockShape.toBlock).flatten := by simp [listV]
  rw [h0U, h0V, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | hm
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    clear h0U h0V
    induction shapes with
    | nil => simp [listU, listV] at hm
    | cons s rest ih =>
      simp only [List.map_cons, List.flatten_cons, listU_append, listV_append] at hm
      rw [zip_append_of_eq_length (listU_length_eq_listV_shape s), List.mem_append] at hm
      rcases hm with h | h
      · exact ⟨[], s, rest, rfl, h⟩
      · obtain ⟨l₁, s', l₂, rfl, h'⟩ := ih h
        exact ⟨s :: l₁, s', l₂, rfl, h'⟩

lemma even_blocks_baseSign {n p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (shapes : List BlockShape) (hval : ∀ s ∈ shapes, s.valid p)
    (base : List (Bool × ℕ))
    (hbase : base = [(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten)
    (hU : (listU base).Perm (List.range (n + 1)))
    (hV : (listV base).Perm (List.range (n + 1))) :
    (-1 : ℤ) ^ (invCount (listU base) + invCount (listV base) + runHSum 0 base) =
      (-1 : ℤ) ^ (shapes.map BlockShape.innerCount).sum := by
  have hblks : ∀ B ∈ shapes.map BlockShape.toBlock, isUVEven B := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨s, hs, rfl⟩ := hB
    exact isUVEven_of_shape hp hp_odd (hval s hs)
  have halt_base : AltList base := by
    rw [hbase]
    have h1 : ∀ ls : List (List (Bool × ℕ)), (∀ B ∈ ls, isUVEven B) → AltList ls.flatten := by
      intro ls hls; induction ls with
      | nil => trivial
      | cons B Bs ih =>
        have hB := hls B List.mem_cons_self
        have hih := ih fun C hC => hls C (List.mem_cons_of_mem B hC)
        have haltB : AltList B := altList_of_isAlt B hB.1.2.1 fun hne => by
          obtain ⟨_, hhd⟩ := hB.2.2
          have hev := hB.2.1
          have hl := (isAlt_last_and_lengths B hne hB.1.2.1).1
          have hne1 : B.length % 2 ≠ 1 := by omega
          simpa [hne1, hhd] using hl
        have happ : ∀ l₁ l₂, AltList l₁ → AltList l₂ → AltList (l₁ ++ l₂) := by
          intro l₁ l₂
          suffices aux : ∀ m, ∀ xs, xs.length ≤ m → AltList xs → AltList l₂ → AltList (xs ++ l₂) from
            aux l₁.length l₁ le_rfl
          intro m; induction m with
          | zero => intro xs hx _ h2; cases xs with | nil => exact h2 | cons _ _ => simp at hx
          | succ m ihm =>
            intro xs hx h1' h2
            cases xs with
            | nil => exact h2
            | cons x1 xs1 =>
              rcases x1 with ⟨s1, u1⟩; cases s1 with
              | true => exact False.elim h1'
              | false =>
                cases xs1 with
                | nil => exact False.elim h1'
                | cons x2 xs2 =>
                  rcases x2 with ⟨s2, v1⟩; cases s2 with
                  | false => exact False.elim h1'
                  | true => exact ihm xs2 (by simp at hx; omega) h1' h2
        rw [List.flatten_cons]; exact happ B Bs.flatten haltB hih
    exact h1 (shapes.map BlockShape.toBlock) hblks
  obtain ⟨a0, b0, hverts0⟩ := exists_pair_of_altList base halt_base hU hV
  have hndU : (listU base).Nodup := hU.nodup_iff.mpr List.nodup_range
  have hndV : (listV base).Nodup := hV.nodup_iff.mpr List.nodup_range
  have hltU : ∀ x ∈ listU base, x < n + 1 := fun x hx => List.mem_range.mp (hU.subset hx)
  have hltV : ∀ x ∈ listV base, x < n + 1 := fun x hx => List.mem_range.mp (hV.subset hx)
  have hdisj_U : ∀ {l₁ l₂ : List BlockShape} {s : BlockShape}, shapes = l₁ ++ s :: l₂ →
      (listU s.toBlock).Nodup ∧
      ∀ q ∈ l₁ ++ l₂, ∀ x ∈ listU s.toBlock, x ∉ listU q.toBlock := by
    intro l₁ l₂ s hsp
    have hnd_sh : (listU (shapes.map BlockShape.toBlock).flatten).Nodup := by
      rw [hbase] at hndU
      have : listU ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten) =
          0 :: listU (shapes.map BlockShape.toBlock).flatten := by simp [listU]
      rw [this, List.nodup_cons] at hndU; exact hndU.2
    rw [hsp, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        listU_append, listU_append] at hnd_sh
    have hnd_s : (listU s.toBlock).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_sh).2.1).1
    refine ⟨hnd_s, fun q hq x hx hxq => ?_⟩
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · have hx1 : x ∈ listU (l₁.map BlockShape.toBlock).flatten := by
        rw [listU_flatten, List.mem_flatten]
        exact ⟨listU q.toBlock, List.mem_map.mpr ⟨q.toBlock, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, hxq⟩
      exact (List.nodup_append.mp hnd_sh).2.2 x hx1 x (List.mem_append_left _ hx) rfl
    · have hx2 : x ∈ listU (l₂.map BlockShape.toBlock).flatten := by
        rw [listU_flatten, List.mem_flatten]
        exact ⟨listU q.toBlock, List.mem_map.mpr ⟨q.toBlock, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, hxq⟩
      exact (List.nodup_append.mp (List.nodup_append.mp hnd_sh).2.1).2.2 x hx x hx2 rfl
  have hdisj_V : ∀ {l₁ l₂ : List BlockShape} {s : BlockShape}, shapes = l₁ ++ s :: l₂ →
      (listV s.toBlock).Nodup ∧
      ∀ q ∈ l₁ ++ l₂, ∀ y ∈ listV s.toBlock, y ∉ listV q.toBlock := by
    intro l₁ l₂ s hsp
    have hnd_sh : (listV (shapes.map BlockShape.toBlock).flatten).Nodup := by
      rw [hbase] at hndV
      have : listV ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten) =
          0 :: listV (shapes.map BlockShape.toBlock).flatten := by simp [listV]
      rw [this, List.nodup_cons] at hndV; exact hndV.2
    rw [hsp, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        listV_append, listV_append] at hnd_sh
    have hnd_s : (listV s.toBlock).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_sh).2.1).1
    refine ⟨hnd_s, fun q hq y hy hyq => ?_⟩
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · have hy1 : y ∈ listV (l₁.map BlockShape.toBlock).flatten := by
        rw [listV_flatten, List.mem_flatten]
        exact ⟨listV q.toBlock, List.mem_map.mpr ⟨q.toBlock, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, hyq⟩
      exact (List.nodup_append.mp hnd_sh).2.2 y hy1 y (List.mem_append_left _ hy) rfl
    · have hy2 : y ∈ listV (l₂.map BlockShape.toBlock).flatten := by
        rw [listV_flatten, List.mem_flatten]
        exact ⟨listV q.toBlock, List.mem_map.mpr ⟨q.toBlock, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, hyq⟩
      exact (List.nodup_append.mp (List.nodup_append.mp hnd_sh).2.1).2.2 y hy y hy2 rfl
  have hfix_of_not_UV : ∀ q ∈ shapes, ∀ k : Fin (n + 1),
      k.val ∉ listU q.toBlock → k.val ∉ listV q.toBlock → permOfShape n q k = k := by
    intro q _ k hnu hnv
    cases q with
    | iso c => rfl
    | one Ls =>
      rw [BlockShape.toBlock, listU_oneBlock] at hnu
      exact cycleFin_apply_of_not_mem 1 Ls k hnu
    | bb u v Ls =>
      rw [BlockShape.toBlock, listU_bBlock] at hnu
      rw [BlockShape.toBlock, listV_bBlock] at hnv
      exact swapFin_apply_of_ne (fun h => hnu (h ▸ List.mem_cons_self))
        (fun h => hnv (h ▸ List.mem_cons_self))
  have hbb_v_is_u : ∀ {l₁ l₂ : List BlockShape} {u v : ℕ} {Ls : List ℕ},
      shapes = l₁ ++ BlockShape.bb u v Ls :: l₂ →
      ∃ l₁' v' Ls' l₂', shapes = l₁' ++ BlockShape.bb v v' Ls' :: l₂' := by
    intro l₁ l₂ u v Ls hsp
    have hs_mem : BlockShape.bb u v Ls ∈ shapes := by rw [hsp]; simp
    have hs_val : (BlockShape.bb u v Ls).valid p := hval _ hs_mem
    have hv_pp : IsOddPP p v := hs_val.2.1
    have hv3 : 3 ≤ v := hv_pp.ge_three hp hp_odd
    have hv_in_U : v ∈ listU base := by
      rw [hbase]
      exact mem_listU_base_of_shape hs_mem (by simp [BlockShape.toBlock, listU_bBlock])
    have hv_in_V : v ∈ listV base := hV.symm.subset (hU.subset hv_in_U)
    rw [hbase] at hv_in_V
    have hv_in_shV : v ∈ listV (shapes.map BlockShape.toBlock).flatten := by
      have : listV ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten) =
          0 :: listV (shapes.map BlockShape.toBlock).flatten := by simp [listV]
      rw [this, List.mem_cons] at hv_in_V
      rcases hv_in_V with h0 | hv_in_shV
      · omega
      · exact hv_in_shV
    rw [listV_flatten, List.mem_flatten] at hv_in_shV
    obtain ⟨vs, hvs, hv_vs⟩ := hv_in_shV
    rw [List.mem_map] at hvs; obtain ⟨B, hB, rfl⟩ := hvs
    rw [List.mem_map] at hB; obtain ⟨q, hq, rfl⟩ := hB
    obtain ⟨l₁', l₂', hsp'⟩ := List.append_of_mem hq
    have hq_val := hval q hq
    cases q with
    | iso c =>
      rw [BlockShape.toBlock, listV_isoBlock, List.mem_singleton] at hv_vs; subst hv_vs
      have hmem_l : BlockShape.iso v ∈ l₁ ++ l₂ := by
        have hm : BlockShape.iso v ∈ l₁ ++ BlockShape.bb u v Ls :: l₂ := by rwa [← hsp]
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h | h | h
        · exact Or.inl h
        · cases h
        · exact Or.inr h
      exfalso
      exact (hdisj_U hsp).2 (.iso v) hmem_l v (by simp [BlockShape.toBlock, listU_bBlock])
        (by simp [BlockShape.toBlock, listU_isoBlock])
    | one Ls' =>
      rw [BlockShape.toBlock, listV_oneBlock, List.mem_append, List.mem_singleton] at hv_vs
      rcases hv_vs with hv_Ls' | hv1
      · have hmem_l : BlockShape.one Ls' ∈ l₁ ++ l₂ := by
          have hm : BlockShape.one Ls' ∈ l₁ ++ BlockShape.bb u v Ls :: l₂ := by rwa [← hsp]
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with h | h | h
          · exact Or.inl h
          · cases h
          · exact Or.inr h
        exfalso
        exact (hdisj_U hsp).2 (.one Ls') hmem_l v (by simp [BlockShape.toBlock, listU_bBlock])
          (by simp [BlockShape.toBlock, listU_oneBlock, hv_Ls'])
      · omega
    | bb u' v' Ls' =>
      rw [BlockShape.toBlock, listV_bBlock, List.mem_cons, List.mem_append, List.mem_singleton] at hv_vs
      rcases hv_vs with rfl | hv_Ls' | hv_sub
      · exact ⟨l₁', v', Ls', l₂', hsp'⟩
      · exfalso
        by_cases hsame : l₁'.length = l₁.length
        · have heq_l : l₁' = l₁ ∧ BlockShape.bb u' v' Ls' = BlockShape.bb u v Ls := by
            have hcat := hsp.symm.trans hsp'
            have hl1 : l₁ = l₁' := by
              have h1 := congrArg (List.take l₁.length) hcat
              simpa [List.take_left, List.take_left', hsame] using h1
            subst hl1
            have htail := List.append_cancel_left hcat
            exact ⟨rfl, (List.cons.inj htail).1.symm⟩
          have hLs_eq : Ls' = Ls := by cases heq_l.2; rfl
          subst hLs_eq
          have hnd_u := (hdisj_U hsp).1
          rw [BlockShape.toBlock, listU_bBlock, List.nodup_cons] at hnd_u
          have hnd_app := List.nodup_append.mp hnd_u.2
          exact hnd_app.2.2 v hv_Ls' v List.mem_cons_self rfl
        · have hmem_other : BlockShape.bb u' v' Ls' ∈ l₁ ++ l₂ :=
            mem_append_of_eq_append_ne_len (hsp'.symm.trans hsp) hsame
          exact (hdisj_U hsp).2 (.bb u' v' Ls') hmem_other v
            (by simp [BlockShape.toBlock, listU_bBlock])
            (by simp [BlockShape.toBlock, listU_bBlock, hv_Ls'])
      · exact (hv_pp.ne_sub_one hp hq_val.2.1 hv_sub).elim
  have hperm_eq : b0 * a0⁻¹ = (shapes.map (permOfShape n)).prod := by
    ext x
    let i : Fin (n + 1) := a0⁻¹ x
    have hxi : a0 i = x := by simp [i]
    have hpair_mem : ((a0 i).val, (b0 i).val) ∈ (listU base).zip (listV base) := by
      have hu : listU base = List.ofFn fun j : Fin (n + 1) => (a0 j).val := by
        rw [← hverts0, listU_verts]
      have hv : listV base = List.ofFn fun j : Fin (n + 1) => (b0 j).val := by
        rw [← hverts0, listV_verts]
      rw [hu, hv]
      have hlen : i.val < ((List.ofFn fun j : Fin (n + 1) => (a0 j).val).zip
          (List.ofFn fun j : Fin (n + 1) => (b0 j).val)).length := by simp [i.isLt]
      have hget : ((List.ofFn fun j : Fin (n + 1) => (a0 j).val).zip
          (List.ofFn fun j : Fin (n + 1) => (b0 j).val))[i.val]'hlen = ((a0 i).val, (b0 i).val) := by
        simp only [List.getElem_zip, List.getElem_ofFn, Fin.eta]
      rw [← hget]
      exact List.getElem_mem hlen
    rw [hxi] at hpair_mem
    have hgoal : ((b0 * a0⁻¹) x).val = (b0 i).val := by simp [i]
    rw [hgoal]
    rw [hbase] at hpair_mem
    rcases mem_zip_base_imp_shape shapes x.val (b0 i).val hpair_mem with ⟨hx0, hb0⟩ | ⟨l₁, s, l₂, hsp, hs_zip⟩
    · rw [hb0]; symm
      have hfix0 : ∀ q ∈ shapes, permOfShape n q x = x := fun q hq => by
        refine hfix_of_not_UV q hq x ?_ ?_
        · intro hm
          have hpos : ∀ z ∈ listU q.toBlock, 0 < z := fun z hz => by
            unfold listU at hz; rw [List.mem_map] at hz; obtain ⟨v, hv, rfl⟩ := hz
            have hq_ev := isUVEven_of_shape hp hp_odd (hval q hq)
            exact listU_pos_of_mem_even hq_ev.1 hq_ev.2.1 v (List.mem_filter.mp hv).1
          have := hpos x.val hm; omega
        · intro hm
          have hpos : ∀ z ∈ listV q.toBlock, 0 < z := fun z hz => by
            unfold listV at hz; rw [List.mem_map] at hz; obtain ⟨v, hv, rfl⟩ := hz
            have hq_ev := isUVEven_of_shape hp hp_odd (hval q hq)
            exact listU_pos_of_mem_even hq_ev.1 hq_ev.2.1 v (List.mem_filter.mp hv).1
          have := hpos x.val hm; omega
      rw [list_prod_apply_of_fix (shapes.map (permOfShape n)) x (by
        intro p hp'; rw [List.mem_map] at hp'; obtain ⟨q, hq, rfl⟩ := hp'; exact hfix0 q hq)]
      exact hx0
    · have hs_mem : s ∈ shapes := by rw [hsp]; simp
      have hs_val : s.valid p := hval s hs_mem
      cases s with
      | iso c =>
        rw [BlockShape.toBlock, listU_isoBlock, listV_isoBlock] at hs_zip
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hs_zip
        obtain ⟨hxc, hbc⟩ := hs_zip
        rw [hbc, ← hxc]; symm
        have hfix : ∀ q ∈ shapes, permOfShape n q x = x := by
          intro q hq; rw [hsp] at hq
          simp only [List.mem_append, List.mem_cons] at hq
          rcases hq with hq | rfl | hq
          · exact hfix_of_not_UV q (by rw [hsp]; simp [hq]) x
              ((hdisj_U hsp).2 q (List.mem_append_left l₂ hq) x.val (by simp [BlockShape.toBlock, listU_isoBlock, hxc]))
              ((hdisj_V hsp).2 q (List.mem_append_left l₂ hq) x.val (by simp [BlockShape.toBlock, listV_isoBlock, hxc]))
          · rfl
          · exact hfix_of_not_UV q (by rw [hsp]; simp [hq]) x
              ((hdisj_U hsp).2 q (List.mem_append_right l₁ hq) x.val (by simp [BlockShape.toBlock, listU_isoBlock, hxc]))
              ((hdisj_V hsp).2 q (List.mem_append_right l₁ hq) x.val (by simp [BlockShape.toBlock, listV_isoBlock, hxc]))
        rw [list_prod_apply_of_fix (shapes.map (permOfShape n)) x (by
          intro p hp'; rw [List.mem_map] at hp'; obtain ⟨q, hq, rfl⟩ := hp'; exact hfix q hq)]
      | one Ls =>
        rw [BlockShape.toBlock, listU_oneBlock, listV_oneBlock] at hs_zip
        have hnd1 : (1 :: Ls).Nodup := by
          have := (hdisj_U hsp).1; rwa [BlockShape.toBlock, listU_oneBlock] at this
        have hlt1 : ∀ z ∈ 1 :: Ls, z < n + 1 := fun z hz =>
          hltU z (hbase.symm ▸ mem_listU_base_of_shape hs_mem (by rw [BlockShape.toBlock, listU_oneBlock]; exact hz))
        have hcyc : (cycleFin n 1 Ls x).val = (b0 i).val :=
          cycleFin_apply_zip 1 Ls hnd1 hlt1 x.val (b0 i).val hs_zip x.isLt
        have hpx_in_V : (cycleFin n 1 Ls x).val ∈ listV (BlockShape.one Ls).toBlock := by
          rw [hcyc, BlockShape.toBlock, listV_oneBlock]
          exact (List.of_mem_zip hs_zip).2
        have hx_in_U : x.val ∈ listU (BlockShape.one Ls).toBlock := by
          rw [BlockShape.toBlock, listU_oneBlock]
          exact (List.of_mem_zip hs_zip).1
        have hpx_in_U : (cycleFin n 1 Ls x).val ∈ listU (BlockShape.one Ls).toBlock := by
          rw [BlockShape.toBlock, listU_oneBlock]
          rw [BlockShape.toBlock, listV_oneBlock, List.mem_append, List.mem_singleton] at hpx_in_V
          rcases hpx_in_V with h | h
          · exact List.mem_cons_of_mem 1 h
          · rw [h]; exact List.mem_cons_self
        have hx_in_V : x.val ∈ listV (BlockShape.one Ls).toBlock := by
          rw [BlockShape.toBlock, listV_oneBlock, List.mem_append, List.mem_singleton]
          rw [BlockShape.toBlock, listU_oneBlock, List.mem_cons] at hx_in_U
          rcases hx_in_U with h | h
          · exact Or.inr h
          · exact Or.inl h
        rw [hsp, List.map_append, List.map_cons]; symm
        rw [list_prod_apply_of_unique (l₁.map (permOfShape n)) (l₂.map (permOfShape n))
          (permOfShape n (.one Ls)) x]
        · exact hcyc
        · intro q hq; rw [List.mem_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
          exact hfix_of_not_UV r (by rw [hsp]; simp [hr]) _
            ((hdisj_U hsp).2 r (List.mem_append_left l₂ hr) _ hpx_in_U)
            ((hdisj_V hsp).2 r (List.mem_append_left l₂ hr) _ hpx_in_V)
        · intro q hq; rw [List.mem_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
          exact hfix_of_not_UV r (by rw [hsp]; simp [hr]) _
            ((hdisj_U hsp).2 r (List.mem_append_right l₁ hr) _ hx_in_U)
            ((hdisj_V hsp).2 r (List.mem_append_right l₁ hr) _ hx_in_V)
      | bb u v Ls =>
        rw [BlockShape.toBlock, listU_bBlock, listV_bBlock, List.zip_cons_cons, List.mem_cons,
            Prod.mk.injEq] at hs_zip
        rcases hs_zip with ⟨hxu, hbu⟩ | hs_zip
        · have hu_lt : u < n + 1 :=
            hltV u (hbase.symm ▸ mem_listV_base_of_shape hs_mem (by simp [BlockShape.toBlock, listV_bBlock]))
          have hpx : swapFin n (u - 1) u x = ⟨u, hu_lt⟩ := by
            have hx_eq : x = ⟨u - 1, by omega⟩ := Fin.ext hxu
            rw [hx_eq, swapFin_apply_left (by omega) hu_lt]
          have hfix_other : ∀ r ∈ l₁ ++ l₂, ∀ k : Fin (n + 1),
              (k.val = u - 1 ∨ k.val = u) → permOfShape n r k = k := by
            intro r hr k hk
            have hr_val : r.valid p := hval r (by rw [hsp]; rw [List.mem_append] at hr; rcases hr with h | h <;> simp [h])
            have hu_pp : IsOddPP p u := hs_val.1
            have hu_odd := hu_pp.odd hp_odd
            have hu3 := hu_pp.ge_three hp hp_odd
            cases r with
            | iso _ => rfl
            | one Ls' =>
              refine cycleFin_apply_of_not_mem 1 Ls' k ?_
              intro hm; rw [List.mem_cons] at hm
              rcases hk with hku | hku
              · rcases hm with hm | hm
                · omega
                · have hodd' := (hr_val k.val hm).odd hp_odd
                  obtain ⟨a, ha⟩ := hu_odd; obtain ⟨b, hb⟩ := hodd'; omega
              · have hu_in_Vr : u ∈ listV (BlockShape.one Ls').toBlock := by
                  rw [BlockShape.toBlock, listV_oneBlock, List.mem_append, List.mem_singleton]
                  rcases hm with hm | hm
                  · omega
                  · exact Or.inl (hku ▸ hm)
                exact (hdisj_V hsp).2 (.one Ls') hr u (by simp [BlockShape.toBlock, listV_bBlock]) hu_in_Vr
            | bb u' v' Ls' =>
              have hu'_pp : IsOddPP p u' := hr_val.1
              have hu'_odd := hu'_pp.odd hp_odd
              have hu'3 := hu'_pp.ge_three hp hp_odd
              have hne_u : u ≠ u' := fun h =>
                (hdisj_V hsp).2 (.bb u' v' Ls') hr u (by simp [BlockShape.toBlock, listV_bBlock])
                  (by simp [BlockShape.toBlock, listV_bBlock, h])
              obtain ⟨a, ha⟩ := hu_odd; obtain ⟨b, hb⟩ := hu'_odd
              exact swapFin_apply_of_ne (by omega) (by omega)
          rw [hsp, List.map_append, List.map_cons]; symm
          rw [list_prod_apply_of_unique (l₁.map (permOfShape n)) (l₂.map (permOfShape n))
            (permOfShape n (.bb u v Ls)) x]
          · dsimp [permOfShape]; rw [hpx]; exact hbu.symm
          · intro q hq; rw [List.mem_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
            exact hfix_other r (List.mem_append_left l₂ hr) _ (Or.inr (by dsimp [permOfShape]; rw [hpx]))
          · intro q hq; rw [List.mem_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
            exact hfix_other r (List.mem_append_right l₁ hr) _ (Or.inl hxu)
        · rw [zip_append_of_eq_length rfl, List.mem_append, List.zip_cons_cons, List.zip_nil_right,
              List.mem_singleton, Prod.mk.injEq] at hs_zip
          rcases hs_zip with hLs_zip | ⟨hxv, hbv⟩
          · have hx_eq_b : x.val = (b0 i).val ∧ x.val ∈ Ls := by
              have hdiag : ∀ (l : List ℕ) (a b : ℕ), (a, b) ∈ l.zip l → a = b ∧ a ∈ l := by
                intro l a b hm; induction l with
                | nil => simp at hm
                | cons L rest ihL =>
                  simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl⟩ | hm
                  · exact ⟨rfl, List.mem_cons_self⟩
                  · obtain ⟨heq, hmem⟩ := ihL hm
                    exact ⟨heq, List.mem_cons_of_mem L hmem⟩
              exact hdiag Ls x.val (b0 i).val hLs_zip
            rw [← hx_eq_b.1]; symm
            have hfix_all : ∀ r ∈ shapes, permOfShape n r x = x := by
              intro r hr
              have hr_val := hval r hr
              have hx_pp : IsOddPP p x.val := hs_val.2.2 x.val hx_eq_b.2
              have hx_odd := hx_pp.odd hp_odd
              have hx3 := hx_pp.ge_three hp hp_odd
              cases r with
              | iso _ => rfl
              | one Ls' =>
                have hmem_l : BlockShape.one Ls' ∈ l₁ ++ l₂ := by
                  rw [hsp] at hr; simp only [List.mem_append, List.mem_cons] at hr ⊢
                  rcases hr with h | h | h
                  · exact Or.inl h
                  · cases h
                  · exact Or.inr h
                refine cycleFin_apply_of_not_mem 1 Ls' x ?_
                intro hm
                exact (hdisj_U hsp).2 (.one Ls') hmem_l x.val
                  (by simp [BlockShape.toBlock, listU_bBlock, hx_eq_b.2])
                  (by simp [BlockShape.toBlock, listU_oneBlock, hm])
              | bb u' v' Ls' =>
                have hu'_pp : IsOddPP p u' := hr_val.1
                have hu'_odd := hu'_pp.odd hp_odd
                have hu'3 := hu'_pp.ge_three hp hp_odd
                have hne_u' : x.val ≠ u' := by
                  intro heq
                  obtain ⟨l₁', l₂', hsp'⟩ := List.append_of_mem hr
                  by_cases hsame : l₁'.length = l₁.length
                  · have heq_sh : BlockShape.bb u' v' Ls' = BlockShape.bb u v Ls := by
                      have hcat := hsp.symm.trans hsp'
                      have hl1 : l₁ = l₁' := by
                        have h1 := congrArg (List.take l₁.length) hcat
                        simpa [List.take_left, List.take_left', hsame] using h1
                      subst hl1
                      exact (List.cons.inj (List.append_cancel_left hcat)).1.symm
                    cases heq_sh
                    have hnd_v := (hdisj_V hsp).1
                    rw [BlockShape.toBlock, listV_bBlock, List.nodup_cons] at hnd_v
                    exact hnd_v.1 (List.mem_append_left [v - 1] (heq ▸ hx_eq_b.2))
                  · have hmem_other : BlockShape.bb u' v' Ls' ∈ l₁ ++ l₂ :=
                      mem_append_of_eq_append_ne_len (hsp'.symm.trans hsp) hsame
                    exact (hdisj_V hsp).2 (.bb u' v' Ls') hmem_other x.val
                      (by simp [BlockShape.toBlock, listV_bBlock, hx_eq_b.2])
                      (by simp [BlockShape.toBlock, listV_bBlock, heq])
                obtain ⟨a, ha⟩ := hx_odd; obtain ⟨b, hb⟩ := hu'_odd
                exact swapFin_apply_of_ne (by omega) hne_u'
            rw [list_prod_apply_of_fix (shapes.map (permOfShape n)) x (by
              intro p hp'; rw [List.mem_map] at hp'; obtain ⟨q, hq, rfl⟩ := hp'; exact hfix_all q hq)]
          · obtain ⟨l₁', v', Ls', l₂', hsp'⟩ := hbb_v_is_u hsp
            have hv_pp : IsOddPP p v := hs_val.2.1
            have hv_odd := hv_pp.odd hp_odd
            have hv3 := hv_pp.ge_three hp hp_odd
            have hv_lt : v < n + 1 := by have := x.isLt; omega
            have hvm_lt : v - 1 < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le v 1) hv_lt
            have hpx : swapFin n (v - 1) v x = ⟨v - 1, hvm_lt⟩ := by
              have hx_eq : x = ⟨v, hv_lt⟩ := Fin.ext hxv
              exact (congrArg (swapFin n (v - 1) v) hx_eq).trans (swapFin_apply_right hvm_lt hv_lt)
            have hfix_other : ∀ r ∈ l₁' ++ l₂', ∀ k : Fin (n + 1),
                (k.val = v - 1 ∨ k.val = v) → permOfShape n r k = k := by
              intro r hr k hk
              have hr_val : r.valid p := hval r (by rw [hsp']; rw [List.mem_append] at hr; rcases hr with h | h <;> simp [h])
              cases r with
              | iso _ => rfl
              | one Ls'' =>
                refine cycleFin_apply_of_not_mem 1 Ls'' k ?_
                intro hm; rw [List.mem_cons] at hm
                rcases hk with hkv | hkv
                · rcases hm with hm | hm
                  · omega
                  · have hodd' := (hr_val k.val hm).odd hp_odd
                    obtain ⟨a, ha⟩ := hv_odd; obtain ⟨b, hb⟩ := hodd'; omega
                · have hv_in_Vr : v ∈ listV (BlockShape.one Ls'').toBlock := by
                    rw [BlockShape.toBlock, listV_oneBlock, List.mem_append, List.mem_singleton]
                    rcases hm with hm | hm
                    · omega
                    · exact Or.inl (hkv ▸ hm)
                  exact (hdisj_V hsp').2 (.one Ls'') hr v (by simp [BlockShape.toBlock, listV_bBlock]) hv_in_Vr
              | bb u'' v'' Ls'' =>
                have hu''_pp : IsOddPP p u'' := hr_val.1
                have hu''_odd := hu''_pp.odd hp_odd
                have hu''3 := hu''_pp.ge_three hp hp_odd
                have hne_v : v ≠ u'' := fun h =>
                  (hdisj_V hsp').2 (.bb u'' v'' Ls'') hr v (by simp [BlockShape.toBlock, listV_bBlock])
                    (by simp [BlockShape.toBlock, listV_bBlock, h])
                obtain ⟨a, ha⟩ := hv_odd; obtain ⟨b, hb⟩ := hu''_odd
                exact swapFin_apply_of_ne (by omega) (by omega)
            rw [hsp', List.map_append, List.map_cons]; symm
            rw [list_prod_apply_of_unique (l₁'.map (permOfShape n)) (l₂'.map (permOfShape n))
              (permOfShape n (.bb v v' Ls')) x]
            · dsimp [permOfShape]; rw [hpx]; exact hbv.symm
            · intro q hq; rw [List.mem_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
              exact hfix_other r (List.mem_append_left l₂' hr) _ (Or.inl (by dsimp [permOfShape]; rw [hpx]))
            · intro q hq; rw [List.mem_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
              exact hfix_other r (List.mem_append_right l₁' hr) _ (Or.inr hxv)
  have ha0b0 : (-1 : ℤ) ^ (invCount (listU base) + invCount (listV base)) =
      ((b0 * a0⁻¹).sign : ℤ) := by
    rw [pow_add, ← hverts0, listU_verts, listV_verts, ← perm_sign_eq_invCount a0,
        ← perm_sign_eq_invCount b0]
    simp [mul_comm]
  rw [pow_add, ha0b0, hperm_eq, list_prod_sign, List.map_map]
  have hH_base : runHSum 0 base = (shapes.map fun s => runHSum 0 s.toBlock).sum := by
    have h00 : runOk 0 [(false, 0), (true, 0)] := ⟨le_rfl, le_rfl, rfl⟩
    rw [hbase, runHSum_append_of_zero h00,
        runHSum_flatten (fun B hB => runPos_imp_runOk 0 B (hblks B hB).1.2.2)]
    simp [runHSum, List.map_map, Function.comp_def]
  rw [hH_base]
  have hpow_sum : ∀ l : List ℕ, (-1 : ℤ) ^ l.sum = (l.map fun m => (-1 : ℤ) ^ m).prod := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp [List.sum_cons, pow_add, ih]
  rw [hpow_sum, hpow_sum, List.map_map, List.map_map]
  have hprod_mul : ∀ (ls : List BlockShape) (f g : BlockShape → ℤ),
      (ls.map f).prod * (ls.map g).prod = (ls.map fun s => f s * g s).prod := by
    intro ls f g; induction ls with
    | nil => simp
    | cons s ss ih => simp only [List.map_cons, List.prod_cons, ← ih]; ring
  rw [hprod_mul]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hs
  have hs_val := hval s hs
  have hH_mod := runHSum_mod_two_of_shape hp hp_odd hs_val
  dsimp only [Function.comp_def]
  cases s with
  | iso c =>
    dsimp only at hH_mod
    rw [neg_one_pow_eq_of_mod_two (show runHSum 0 (BlockShape.iso c).toBlock % 2 = 0 % 2 by omega)]
    simp [permOfShape, BlockShape.innerCount]
  | one Ls =>
    dsimp only at hH_mod
    have hnd1 : (1 :: Ls).Nodup := by
      have := (hdisj_U hsp).1; rwa [BlockShape.toBlock, listU_oneBlock] at this
    have hlt1 : ∀ z ∈ 1 :: Ls, z < n + 1 := fun z hz =>
      hltU z (hbase.symm ▸ mem_listU_base_of_shape hs (by rw [BlockShape.toBlock, listU_oneBlock]; exact hz))
    rw [neg_one_pow_eq_of_mod_two (show runHSum 0 (BlockShape.one Ls).toBlock % 2 = 0 % 2 by omega)]
    simp [permOfShape, cycleFin_sign 1 Ls hnd1 hlt1, BlockShape.innerCount]
  | bb u v Ls =>
    dsimp only at hH_mod
    have hu3 := hs_val.1.ge_three hp hp_odd
    have hu_lt : u < n + 1 :=
      hltV u (hbase.symm ▸ mem_listV_base_of_shape hs (by simp [BlockShape.toBlock, listV_bBlock]))
    rw [neg_one_pow_eq_of_mod_two hH_mod]
    simp only [permOfShape, swapFin_sign (by omega : u - 1 < n + 1) hu_lt (by omega),
      BlockShape.innerCount, pow_add, pow_one]
    ring


-- Module 3: minSplitToggle involution on BlockShape lists and odd_primePow_sum_zero

-- Helpers: minNat, splitAt, findStartBB, findInner, BlockShape.toBlock injectivity

def minNat : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: xs => min x (minNat (y :: xs))

lemma minNat_mem : ∀ {l : List ℕ}, l ≠ [] → minNat l ∈ l
  | [], h => (h rfl).elim
  | [_], _ => List.mem_cons_self
  | x :: y :: xs, _ => by
    simp only [minNat]
    rcases le_total x (minNat (y :: xs)) with h | h
    · rw [min_eq_left h]; exact List.mem_cons_self
    · rw [min_eq_right h]; exact List.mem_cons_of_mem x (minNat_mem (by simp))

lemma minNat_le : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → minNat l ≤ a
  | [], _, h => (List.not_mem_nil h).elim
  | [x], a, h => by rw [List.mem_singleton] at h; subst h; exact le_rfl
  | x :: y :: xs, a, h => by
    simp only [minNat]
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (minNat_le h)

lemma minNat_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) : minNat l₁ = minNat l₂ := by
  cases l₁ with
  | nil => rw [hp.nil_eq]
  | cons x xs =>
    have hne1 : x :: xs ≠ [] := by simp
    have hne2 : l₂ ≠ [] := fun h => by
      have hlen := hp.length_eq; subst h; simp at hlen
    exact le_antisymm
      (minNat_le (hp.symm.subset (minNat_mem hne2)))
      (minNat_le (hp.subset (minNat_mem hne1)))

def splitAt (x : ℕ) : List ℕ → Option (List ℕ × List ℕ)
  | [] => none
  | y :: ys =>
    if y = x then some ([], ys)
    else (splitAt x ys).map fun t => (y :: t.1, t.2)

lemma splitAt_spec {x : ℕ} : ∀ {l pre suf : List ℕ}, splitAt x l = some (pre, suf) →
    l = pre ++ [x] ++ suf ∧ x ∉ pre
  | [], _, _, h => by simp [splitAt] at h
  | y :: ys, pre, suf, h => by
    simp only [splitAt] at h
    split_ifs at h with hy
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [hy], by simp⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨pre', suf'⟩, hs, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨hl, hnot⟩ := splitAt_spec hs
      refine ⟨by simpa using congrArg (y :: ·) hl, fun hm => ?_⟩
      rw [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hy rfl
      · exact hnot hm

lemma splitAt_of_decomp {x : ℕ} : ∀ {pre suf : List ℕ}, x ∉ pre →
    splitAt x (pre ++ [x] ++ suf) = some (pre, suf)
  | [], suf, _ => by simp [splitAt]
  | y :: ys, suf, hnot => by
    have hne : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    simp only [List.cons_append, splitAt, if_neg hne, splitAt_of_decomp hnot']
    rfl

lemma splitAt_none_of_not_mem {x : ℕ} : ∀ {l : List ℕ}, x ∉ l → splitAt x l = none
  | [], _ => rfl
  | y :: ys, hnot => by
    have hne : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    simp [splitAt, hne, splitAt_none_of_not_mem hnot']

lemma splitAt_isSome_of_mem {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → (splitAt x l).isSome
  | [], h => (List.not_mem_nil h).elim
  | y :: ys, h => by
    simp only [splitAt]
    rw [List.mem_cons] at h
    split_ifs with hy
    · rfl
    · rcases h with rfl | h
      · exact (hy rfl).elim
      · simp [splitAt_isSome_of_mem h]

def findStartBB (L0 : ℕ) : List BlockShape → Option (ℕ × List ℕ)
  | [] => none
  | .bb u v suf :: rest => if u = L0 then some (v, suf) else findStartBB L0 rest
  | _ :: rest => findStartBB L0 rest

lemma findStartBB_some_mem {L0 v : ℕ} {suf : List ℕ} :
    ∀ {shapes : List BlockShape}, findStartBB L0 shapes = some (v, suf) →
      BlockShape.bb L0 v suf ∈ shapes
  | [], h => by simp [findStartBB] at h
  | s :: rest, h => by
    cases s with
    | iso _ => exact List.mem_cons_of_mem _ (findStartBB_some_mem h)
    | one _ => exact List.mem_cons_of_mem _ (findStartBB_some_mem h)
    | bb u v' suf' =>
      simp only [findStartBB] at h
      split_ifs at h with hu
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; subst hu; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (findStartBB_some_mem h)

lemma findStartBB_none_iff {L0 : ℕ} : ∀ {shapes : List BlockShape},
    findStartBB L0 shapes = none ↔ ∀ v suf, BlockShape.bb L0 v suf ∉ shapes
  | [] => by simp [findStartBB]
  | s :: rest => by
    cases s with
    | iso _ => simp [findStartBB, findStartBB_none_iff]
    | one _ => simp [findStartBB, findStartBB_none_iff]
    | bb u v' suf' =>
      simp only [findStartBB]
      split_ifs with hu
      · subst hu
        constructor
        · intro h; simp at h
        · intro h; exact (h v' suf' List.mem_cons_self).elim
      · rw [findStartBB_none_iff]
        constructor
        · intro h v suf hm
          rw [List.mem_cons] at hm
          rcases hm with hm | hm
          · cases hm; exact hu rfl
          · exact h v suf hm
        · intro h v suf hm
          exact h v suf (List.mem_cons_of_mem _ hm)

lemma findStartBB_eq_some_of_unique {L0 v : ℕ} {suf : List ℕ} :
    ∀ {shapes : List BlockShape}, BlockShape.bb L0 v suf ∈ shapes →
      (∀ v' suf', BlockShape.bb L0 v' suf' ∈ shapes → v' = v ∧ suf' = suf) →
      findStartBB L0 shapes = some (v, suf)
  | [], hm, _ => (List.not_mem_nil hm).elim
  | s :: rest, hm, huniq => by
    cases s with
    | iso _ =>
      simp only [findStartBB]
      rw [List.mem_cons] at hm
      rcases hm with hm | hm
      · cases hm
      · exact findStartBB_eq_some_of_unique hm fun v' suf' h =>
          huniq v' suf' (List.mem_cons_of_mem _ h)
    | one _ =>
      simp only [findStartBB]
      rw [List.mem_cons] at hm
      rcases hm with hm | hm
      · cases hm
      · exact findStartBB_eq_some_of_unique hm fun v' suf' h =>
          huniq v' suf' (List.mem_cons_of_mem _ h)
    | bb u v' suf' =>
      simp only [findStartBB]
      split_ifs with hu
      · subst hu
        obtain ⟨rfl, rfl⟩ := huniq v' suf' List.mem_cons_self
        rfl
      · rw [List.mem_cons] at hm
        rcases hm with hm | hm
        · cases hm; exact (hu rfl).elim
        · exact findStartBB_eq_some_of_unique hm fun v'' suf'' h =>
            huniq v'' suf'' (List.mem_cons_of_mem _ h)

def findInner (L0 : ℕ) : List BlockShape → Option (Option ℕ × List ℕ)
  | [] => none
  | .one Ls :: rest =>
    match splitAt L0 Ls with
    | some (_, suf) => some (none, suf)
    | none => findInner L0 rest
  | .bb _ v Ls :: rest =>
    match splitAt L0 Ls with
    | some (_, suf) => some (some v, suf)
    | none => findInner L0 rest
  | _ :: rest => findInner L0 rest

lemma findInner_one_of_unique {L0 : ℕ} {pre suf : List ℕ} :
    ∀ {shapes : List BlockShape}, BlockShape.one (pre ++ [L0] ++ suf) ∈ shapes →
      L0 ∉ pre →
      (∀ Ls, BlockShape.one Ls ∈ shapes → L0 ∈ Ls → Ls = pre ++ [L0] ++ suf) →
      (∀ u v Ls, BlockShape.bb u v Ls ∈ shapes → L0 ∉ Ls) →
      findInner L0 shapes = some (none, suf)
  | [], hm, _, _, _ => (List.not_mem_nil hm).elim
  | s :: rest, hm, hnot, hone, hbb => by
    cases s with
    | iso _ =>
      simp only [findInner]
      rw [List.mem_cons] at hm
      rcases hm with h | hm
      · cases h
      · exact findInner_one_of_unique hm hnot
          (fun Ls h => hone Ls (List.mem_cons_of_mem _ h))
          (fun u v Ls h => hbb u v Ls (List.mem_cons_of_mem _ h))
    | one Ls =>
      simp only [findInner]
      by_cases hL : L0 ∈ Ls
      · have heq := hone Ls List.mem_cons_self hL
        subst heq
        rw [splitAt_of_decomp hnot]
      · rw [splitAt_none_of_not_mem hL]
        rw [List.mem_cons] at hm
        rcases hm with h | hm
        · cases h; exact (hL (by simp)).elim
        · exact findInner_one_of_unique hm hnot
            (fun Ls' h => hone Ls' (List.mem_cons_of_mem _ h))
            (fun u v Ls' h => hbb u v Ls' (List.mem_cons_of_mem _ h))
    | bb u v Ls =>
      simp only [findInner]
      rw [splitAt_none_of_not_mem (hbb u v Ls List.mem_cons_self)]
      rw [List.mem_cons] at hm
      rcases hm with h | hm
      · cases h
      · exact findInner_one_of_unique hm hnot
          (fun Ls' h => hone Ls' (List.mem_cons_of_mem _ h))
          (fun u' v' Ls' h => hbb u' v' Ls' (List.mem_cons_of_mem _ h))

lemma findInner_bb_of_unique {L0 u0 v0 : ℕ} {pre suf : List ℕ} :
    ∀ {shapes : List BlockShape}, BlockShape.bb u0 v0 (pre ++ [L0] ++ suf) ∈ shapes →
      L0 ∉ pre →
      (∀ Ls, BlockShape.one Ls ∈ shapes → L0 ∉ Ls) →
      (∀ u v Ls, BlockShape.bb u v Ls ∈ shapes → L0 ∈ Ls → v = v0 ∧ Ls = pre ++ [L0] ++ suf) →
      findInner L0 shapes = some (some v0, suf)
  | [], hm, _, _, _ => (List.not_mem_nil hm).elim
  | s :: rest, hm, hnot, hone, hbb => by
    cases s with
    | iso _ =>
      simp only [findInner]
      rw [List.mem_cons] at hm
      rcases hm with h | hm
      · cases h
      · exact findInner_bb_of_unique hm hnot
          (fun Ls h => hone Ls (List.mem_cons_of_mem _ h))
          (fun u v Ls h => hbb u v Ls (List.mem_cons_of_mem _ h))
    | one Ls =>
      simp only [findInner]
      rw [splitAt_none_of_not_mem (hone Ls List.mem_cons_self)]
      rw [List.mem_cons] at hm
      rcases hm with h | hm
      · cases h
      · exact findInner_bb_of_unique hm hnot
          (fun Ls' h => hone Ls' (List.mem_cons_of_mem _ h))
          (fun u v Ls' h => hbb u v Ls' (List.mem_cons_of_mem _ h))
    | bb u v Ls =>
      simp only [findInner]
      by_cases hL : L0 ∈ Ls
      · obtain ⟨rfl, rfl⟩ := hbb u v Ls List.mem_cons_self hL
        rw [splitAt_of_decomp hnot]
      · rw [splitAt_none_of_not_mem hL]
        rw [List.mem_cons] at hm
        rcases hm with h | hm
        · cases h; exact (hL (by simp)).elim
        · exact findInner_bb_of_unique hm hnot
            (fun Ls' h => hone Ls' (List.mem_cons_of_mem _ h))
            (fun u' v' Ls' h => hbb u' v' Ls' (List.mem_cons_of_mem _ h))

lemma BlockShape.toBlock_inj {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {s₁ s₂ : BlockShape}
    (h1 : s₁.valid p) (h2 : s₂.valid p) (heq : s₁.toBlock = s₂.toBlock) : s₁ = s₂ := by
  have hU := congrArg listU heq
  have hV := congrArg listV heq
  cases s₁ with
  | iso c₁ =>
    cases s₂ with
    | iso c₂ =>
      simp only [BlockShape.toBlock, listU_isoBlock, List.cons.injEq, and_true] at hU
      rw [hU]
    | one Ls₂ =>
      simp only [BlockShape.toBlock, listU_isoBlock, listU_oneBlock, List.cons.injEq] at hU
      dsimp [BlockShape.valid] at h1; omega
    | bb u₂ v₂ Ls₂ =>
      have hlen := congrArg List.length hU
      simp [BlockShape.toBlock, listU_isoBlock, listU_bBlock] at hlen
  | one Ls₁ =>
    cases s₂ with
    | iso c₂ =>
      simp only [BlockShape.toBlock, listU_oneBlock, listU_isoBlock, List.cons.injEq] at hU
      dsimp [BlockShape.valid] at h2; omega
    | one Ls₂ =>
      simp only [BlockShape.toBlock, listU_oneBlock, List.cons.injEq, true_and] at hU
      rw [hU]
    | bb u₂ v₂ Ls₂ =>
      simp only [BlockShape.toBlock, listU_oneBlock, listU_bBlock, List.cons.injEq] at hU
      have := h2.1.ge_three hp hp_odd; omega
  | bb u₁ v₁ Ls₁ =>
    cases s₂ with
    | iso c₂ =>
      have hlen := congrArg List.length hU
      simp [BlockShape.toBlock, listU_isoBlock, listU_bBlock] at hlen
    | one Ls₂ =>
      simp only [BlockShape.toBlock, listU_oneBlock, listU_bBlock, List.cons.injEq] at hU
      have := h1.1.ge_three hp hp_odd; omega
    | bb u₂ v₂ Ls₂ =>
      simp only [BlockShape.toBlock, listU_bBlock, List.cons.injEq] at hU
      simp only [BlockShape.toBlock, listV_bBlock, List.cons.injEq] at hV
      obtain ⟨rfl, _⟩ := hV
      have htail : Ls₁ ++ [v₁] = Ls₂ ++ [v₂] := hU.2
      have hlast := List.append_inj_right' htail rfl
      have hinit := List.append_inj_left' htail rfl
      simp only [List.cons.injEq, and_true] at hlast
      rw [hinit, hlast]

-- Elementwise toggleFn on BlockShape lists

def toggleFn (shapes : List BlockShape) : BlockShape → BlockShape :=
  let L0 := minNat (shapes.map BlockShape.splits).flatten
  match findStartBB L0 shapes with
  | some (v, suf) =>
    if v = L0 then
      fun s => match s with
        | .one pre => .one (pre ++ [L0] ++ suf)
        | .bb u' v' Ls' => if u' = L0 ∧ v' = L0 then .iso (L0 - 1) else .bb u' v' Ls'
        | _ => s
    else
      fun s => match s with
        | .bb u' v' pre =>
          if u' = L0 then .iso (L0 - 1)
          else if v' = L0 then .bb u' v (pre ++ [L0] ++ suf)
          else .bb u' v' pre
        | _ => s
  | none =>
    match findInner L0 shapes with
    | some (none, suf) =>
      fun s => match s with
        | .one Ls => match splitAt L0 Ls with
                     | some (pre, _) => .one pre
                     | none => .one Ls
        | .iso c => if c = L0 - 1 then .bb L0 L0 suf else .iso c
        | _ => s
    | some (some v, suf) =>
      fun s => match s with
        | .bb u' v' Ls => match splitAt L0 Ls with
                          | some (pre, _) => .bb u' L0 pre
                          | none => .bb u' v' Ls
        | .iso c => if c = L0 - 1 then .bb L0 v suf else .iso c
        | _ => s
    | none => id

-- Helper: if shapes = l₁ ++ x :: l₂ and y ∈ l₁ ++ l₂, then shapes.Perm (x :: y :: rest)!
lemma perm_extract_two {α : Type*} {shapes l₁ l₂ : List α} {x y : α}
    (h1 : shapes = l₁ ++ x :: l₂) (hy : y ∈ l₁ ++ l₂) :
    ∃ rest : List α, shapes.Perm (x :: y :: rest) := by
  have hp1 : shapes.Perm (x :: (l₁ ++ l₂)) := by
    rw [h1]; exact List.perm_middle
  obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hy
  have hp2 : (l₁ ++ l₂).Perm (y :: (m₁ ++ m₂)) := by
    rw [hm]; exact List.perm_middle
  exact ⟨m₁ ++ m₂, hp1.trans (List.Perm.cons x hp2)⟩

lemma list_map_eq_self {α : Type*} {l : List α} {f : α → α} (h : ∀ x ∈ l, f x = x) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

lemma perm_listU_flatten {l₁ l₂ : List BlockShape} (hp : l₁.Perm l₂) :
    (listU (l₁.map BlockShape.toBlock).flatten).Perm (listU (l₂.map BlockShape.toBlock).flatten) := by
  rw [listU_flatten, listU_flatten]
  exact ((hp.map BlockShape.toBlock).map listU).flatten

lemma perm_listV_flatten {l₁ l₂ : List BlockShape} (hp : l₁.Perm l₂) :
    (listV (l₁.map BlockShape.toBlock).flatten).Perm (listV (l₂.map BlockShape.toBlock).flatten) := by
  rw [listV_flatten, listV_flatten]
  exact ((hp.map BlockShape.toBlock).map listV).flatten

lemma map_perm_of_fix_rest {α : Type*} {shapes rest : List α} {x y : α} (f : α → α)
    (hp : shapes.Perm (x :: y :: rest)) (hfix : ∀ z ∈ rest, f z = z) :
    (shapes.map f).Perm (f x :: f y :: rest) := by
  have h1 := hp.map f
  simp only [List.map_cons] at h1
  have h2 : rest.map f = rest := list_map_eq_self hfix
  rwa [h2] at h1

-- Main structural lemma for toggleFn on a valid odd prime-power shape list

lemma toggleFn_step {n p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (shapes : List BlockShape) (hval : ∀ s ∈ shapes, s.valid p)
    (hU : (listU ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten)).Perm (List.range (n + 1)))
    (hV : (listV ([(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten)).Perm (List.range (n + 1)))
    (hne : (shapes.map BlockShape.splits).flatten ≠ []) :
    let f := toggleFn shapes
    let shapes' := shapes.map f
    (∀ s ∈ shapes', s.valid p) ∧
    (listU (shapes'.map BlockShape.toBlock).flatten).Perm (listU (shapes.map BlockShape.toBlock).flatten) ∧
    (listV (shapes'.map BlockShape.toBlock).flatten).Perm (listV (shapes.map BlockShape.toBlock).flatten) ∧
    ((shapes'.map BlockShape.splits).flatten).Perm ((shapes.map BlockShape.splits).flatten) ∧
    (∀ s ∈ shapes, ((listU (f s).toBlock).length + (listU (f s).toBlock).sum) % 2 =
      ((listU s.toBlock).length + (listU s.toBlock).sum) % 2) ∧
    ((shapes'.map BlockShape.innerCount).sum + (shapes.map BlockShape.innerCount).sum) % 2 = 1 ∧
    (∀ s ∈ shapes, toggleFn shapes' (f s) = s) := by
  set base := [(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten
  set L0 := minNat (shapes.map BlockShape.splits).flatten with hL0_def
  have hL0_mem : L0 ∈ (shapes.map BlockShape.splits).flatten := minNat_mem hne
  have hL0_pp : IsOddPP p L0 := by
    rw [List.mem_flatten] at hL0_mem
    obtain ⟨sp, hsp, hL0_sp⟩ := hL0_mem
    rw [List.mem_map] at hsp; obtain ⟨s, hs, rfl⟩ := hsp
    have hsv := hval s hs
    cases s with
    | iso _ => simp [BlockShape.splits] at hL0_sp
    | one Ls => exact hsv L0 hL0_sp
    | bb u v Ls =>
      simp only [BlockShape.splits, List.mem_append, List.mem_singleton] at hL0_sp
      rcases hL0_sp with h | rfl
      · exact hsv.2.2 L0 h
      · exact hsv.2.1
  have hL0_ge3 : 3 ≤ L0 := hL0_pp.ge_three hp hp_odd
  have hL0_odd : Odd L0 := hL0_pp.odd hp_odd
  have hL0m_even : Even (L0 - 1) := by
    obtain ⟨k, hk⟩ := hL0_odd; exact ⟨k, by omega⟩
  have hndU : (listU (shapes.map BlockShape.toBlock).flatten).Nodup := by
    have h1 := hU.nodup_iff.mpr List.nodup_range
    have h0 : listU base = 0 :: listU (shapes.map BlockShape.toBlock).flatten := by simp [base, listU]
    rw [h0, List.nodup_cons] at h1; exact h1.2
  have hndV : (listV (shapes.map BlockShape.toBlock).flatten).Nodup := by
    have h1 := hV.nodup_iff.mpr List.nodup_range
    have h0 : listV base = 0 :: listV (shapes.map BlockShape.toBlock).flatten := by simp [base, listV]
    rw [h0, List.nodup_cons] at h1; exact h1.2
  -- Disjointness helpers for any split shapes = l₁ ++ s :: l₂
  have hdisj_U : ∀ {l₁ l₂ : List BlockShape} {s : BlockShape}, shapes = l₁ ++ s :: l₂ →
      (listU s.toBlock).Nodup ∧
      ∀ q ∈ l₁ ++ l₂, ∀ x ∈ listU s.toBlock, x ∉ listU q.toBlock := by
    intro l₁ l₂ s hsp
    have hnd_sh := hndU
    rw [hsp, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        listU_append, listU_append] at hnd_sh
    refine ⟨(List.nodup_append.mp (List.nodup_append.mp hnd_sh).2.1).1, fun q hq x hx hxq => ?_⟩
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · have hx1 : x ∈ listU (l₁.map BlockShape.toBlock).flatten := by
        rw [listU_flatten, List.mem_flatten]
        exact ⟨listU q.toBlock, List.mem_map.mpr ⟨q.toBlock, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, hxq⟩
      exact (List.nodup_append.mp hnd_sh).2.2 x hx1 x (List.mem_append_left _ hx) rfl
    · have hx2 : x ∈ listU (l₂.map BlockShape.toBlock).flatten := by
        rw [listU_flatten, List.mem_flatten]
        exact ⟨listU q.toBlock, List.mem_map.mpr ⟨q.toBlock, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, hxq⟩
      exact (List.nodup_append.mp (List.nodup_append.mp hnd_sh).2.1).2.2 x hx x hx2 rfl
  have hdisj_V : ∀ {l₁ l₂ : List BlockShape} {s : BlockShape}, shapes = l₁ ++ s :: l₂ →
      (listV s.toBlock).Nodup ∧
      ∀ q ∈ l₁ ++ l₂, ∀ y ∈ listV s.toBlock, y ∉ listV q.toBlock := by
    intro l₁ l₂ s hsp
    have hnd_sh := hndV
    rw [hsp, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        listV_append, listV_append] at hnd_sh
    refine ⟨(List.nodup_append.mp (List.nodup_append.mp hnd_sh).2.1).1, fun q hq y hy hyq => ?_⟩
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · have hy1 : y ∈ listV (l₁.map BlockShape.toBlock).flatten := by
        rw [listV_flatten, List.mem_flatten]
        exact ⟨listV q.toBlock, List.mem_map.mpr ⟨q.toBlock, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, hyq⟩
      exact (List.nodup_append.mp hnd_sh).2.2 y hy1 y (List.mem_append_left _ hy) rfl
    · have hy2 : y ∈ listV (l₂.map BlockShape.toBlock).flatten := by
        rw [listV_flatten, List.mem_flatten]
        exact ⟨listV q.toBlock, List.mem_map.mpr ⟨q.toBlock, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩, hyq⟩
      exact (List.nodup_append.mp (List.nodup_append.mp hnd_sh).2.1).2.2 y hy y hy2 rfl
  have hL0_lt : L0 < n + 1 := by
    have hmU : L0 ∈ listU base := by
      rw [List.mem_flatten] at hL0_mem
      obtain ⟨sp, hsp, hL0_sp⟩ := hL0_mem
      rw [List.mem_map] at hsp; obtain ⟨s, hs, rfl⟩ := hsp
      refine mem_listU_base_of_shape hs ?_
      cases s with
      | iso _ => simp [BlockShape.splits] at hL0_sp
      | one Ls => simp only [BlockShape.splits] at hL0_sp; simp [BlockShape.toBlock, listU_oneBlock, hL0_sp]
      | bb u v Ls => simp only [BlockShape.splits] at hL0_sp; simp [BlockShape.toBlock, listU_bBlock, hL0_sp]
    exact List.mem_range.mp (hU.subset hmU)
  -- Helper: any x ∈ 1..n appears in listU s.toBlock for some s ∈ shapes
  have hex_in_U : ∀ x : ℕ, 1 ≤ x → x < n + 1 → ∃ s ∈ shapes, x ∈ listU s.toBlock := by
    intro x hx1 hxlt
    have hm : x ∈ listU base := hU.symm.subset (List.mem_range.mpr hxlt)
    have h0 : listU base = 0 :: listU (shapes.map BlockShape.toBlock).flatten := by simp [base, listU]
    rw [h0, List.mem_cons] at hm
    rcases hm with h0' | hm
    · omega
    · rw [listU_flatten, List.mem_flatten] at hm
      obtain ⟨us, hus, hxus⟩ := hm
      rw [List.mem_map] at hus; obtain ⟨B, hB, rfl⟩ := hus
      rw [List.mem_map] at hB; obtain ⟨s, hs, rfl⟩ := hB
      exact ⟨s, hs, hxus⟩
  have hex_in_V : ∀ x : ℕ, 1 ≤ x → x < n + 1 → ∃ s ∈ shapes, x ∈ listV s.toBlock := by
    intro x hx1 hxlt
    have hm : x ∈ listV base := hV.symm.subset (List.mem_range.mpr hxlt)
    have h0 : listV base = 0 :: listV (shapes.map BlockShape.toBlock).flatten := by simp [base, listV]
    rw [h0, List.mem_cons] at hm
    rcases hm with h0' | hm
    · omega
    · rw [listV_flatten, List.mem_flatten] at hm
      obtain ⟨vs, hvs, hxvs⟩ := hm
      rw [List.mem_map] at hvs; obtain ⟨B, hB, rfl⟩ := hvs
      rw [List.mem_map] at hB; obtain ⟨s, hs, rfl⟩ := hB
      exact ⟨s, hs, hxvs⟩
  -- Helper: given a 2-element permutation shapes.Perm (x :: y :: rest) with f fixing rest,
  -- reduce all global listU/listV/splits/innerCount goals to 2-element local checks!
  have htwo : ∀ (f : BlockShape → BlockShape) (x y : BlockShape) (rest : List BlockShape),
      shapes.Perm (x :: y :: rest) → (∀ z ∈ rest, f z = z) →
      (f x).valid p → (f y).valid p →
      (listU (f x).toBlock ++ listU (f y).toBlock).Perm (listU x.toBlock ++ listU y.toBlock) →
      (listV (f x).toBlock ++ listV (f y).toBlock).Perm (listV x.toBlock ++ listV y.toBlock) →
      ((f x).splits ++ (f y).splits).Perm (x.splits ++ y.splits) →
      ((listU (f x).toBlock).length + (listU (f x).toBlock).sum) % 2 =
        ((listU x.toBlock).length + (listU x.toBlock).sum) % 2 →
      ((listU (f y).toBlock).length + (listU (f y).toBlock).sum) % 2 =
        ((listU y.toBlock).length + (listU y.toBlock).sum) % 2 →
      ((f x).innerCount + (f y).innerCount + x.innerCount + y.innerCount) % 2 = 1 →
      (∀ s ∈ shapes, toggleFn (shapes.map f) (f s) = s) →
      (∀ s ∈ shapes.map f, s.valid p) ∧
      (listU ((shapes.map f).map BlockShape.toBlock).flatten).Perm
        (listU (shapes.map BlockShape.toBlock).flatten) ∧
      (listV ((shapes.map f).map BlockShape.toBlock).flatten).Perm
        (listV (shapes.map BlockShape.toBlock).flatten) ∧
      (((shapes.map f).map BlockShape.splits).flatten).Perm
        ((shapes.map BlockShape.splits).flatten) ∧
      (∀ s ∈ shapes, ((listU (f s).toBlock).length + (listU (f s).toBlock).sum) % 2 =
        ((listU s.toBlock).length + (listU s.toBlock).sum) % 2) ∧
      (((shapes.map f).map BlockShape.innerCount).sum + (shapes.map BlockShape.innerCount).sum) % 2 = 1 ∧
      (∀ s ∈ shapes, toggleFn (shapes.map f) (f s) = s) := by
    intro f x y rest hperm hfix hfxv hfyv hpU hpV hpS hparx hpary hinn hinv
    have hperm' := map_perm_of_fix_rest f hperm hfix
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hinv⟩
    · intro s hs
      have hm := hperm'.subset hs
      simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      · exact hfxv
      · exact hfyv
      · exact hval s (hperm.symm.subset (List.mem_cons_of_mem x (List.mem_cons_of_mem y hm)))
    · have h1 := perm_listU_flatten hperm'
      have h2 := perm_listU_flatten hperm
      simp only [List.map_cons, List.flatten_cons, listU_append, ← List.append_assoc] at h1 h2
      exact h1.trans ((hpU.append_right _).trans h2.symm)
    · have h1 := perm_listV_flatten hperm'
      have h2 := perm_listV_flatten hperm
      simp only [List.map_cons, List.flatten_cons, listV_append, ← List.append_assoc] at h1 h2
      exact h1.trans ((hpV.append_right _).trans h2.symm)
    · have h1 := (hperm'.map BlockShape.splits).flatten
      have h2 := (hperm.map BlockShape.splits).flatten
      simp only [List.map_cons, List.flatten_cons, ← List.append_assoc] at h1 h2
      exact h1.trans ((hpS.append_right _).trans h2.symm)
    · intro s hs
      have hm := hperm.subset hs
      simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      · exact hparx
      · exact hpary
      · rw [hfix s hm]
    · have h1 := (hperm'.map BlockShape.innerCount).sum_eq
      have h2 := (hperm.map BlockShape.innerCount).sum_eq
      simp only [List.map_cons, List.sum_cons] at h1 h2
      omega
  -- Now split on `findStartBB L0 shapes`!
  cases hfind : findStartBB L0 shapes with
  | some p_bb =>
    rcases p_bb with ⟨v, suf⟩
    have hbb_mem : BlockShape.bb L0 v suf ∈ shapes := findStartBB_some_mem hfind
    obtain ⟨l₁, l₂, hsp_bb⟩ := List.append_of_mem hbb_mem
    have hbb_val := hval _ hbb_mem
    have hv_pp : IsOddPP p v := hbb_val.2.1
    have hsuf_pp : ∀ L ∈ suf, IsOddPP p L := hbb_val.2.2
    -- Note: no other block in l₁ ++ l₂ has L0 in listV (in particular no other bb starts with L0)
    have hno_other_V : ∀ q ∈ l₁ ++ l₂, L0 ∉ listV q.toBlock := fun q hq =>
      (hdisj_V hsp_bb).2 q hq L0 (by simp [BlockShape.toBlock, listV_bBlock])
    -- Also no other block in l₁ ++ l₂ has L0 - 1 in listU
    have hno_other_L0m : ∀ q ∈ l₁ ++ l₂, L0 - 1 ∉ listU q.toBlock := fun q hq =>
      (hdisj_U hsp_bb).2 q hq (L0 - 1) (by simp [BlockShape.toBlock, listU_bBlock])
    by_cases hvL0 : v = L0
    · -- CASE B1: Self-loop bb L0 L0 suf + unique one pre!
      subst hvL0
      have htoggle_eq : toggleFn shapes = fun s => match s with
          | .one pre => .one (pre ++ [L0] ++ suf)
          | .bb u' v' Ls' => if u' = L0 ∧ v' = L0 then .iso (L0 - 1) else .bb u' v' Ls'
          | _ => s := by
        unfold toggleFn; dsimp only; rw [← hL0_def, hfind]; simp
      -- Find the unique .one pre ∈ l₁ ++ l₂!
      obtain ⟨s1, hs1_mem, h1_in⟩ := hex_in_U 1 le_rfl (by omega)
      have hs1_one : ∃ pre, s1 = BlockShape.one pre := by
        have hs1v := hval s1 hs1_mem
        cases s1 with
        | iso c =>
          rw [BlockShape.toBlock, listU_isoBlock, List.mem_singleton] at h1_in
          dsimp [BlockShape.valid] at hs1v; omega
        | one pre => exact ⟨pre, rfl⟩
        | bb u' v' Ls' =>
          rw [BlockShape.toBlock, listU_bBlock, List.mem_cons, List.mem_append, List.mem_singleton] at h1_in
          have := hs1v.1.ge_three hp hp_odd
          have := hs1v.2.1.ge_three hp hp_odd
          rcases h1_in with h | h | h
          · omega
          · have := (hs1v.2.2 1 h).ge_three hp hp_odd; omega
          · omega
      obtain ⟨pre, rfl⟩ := hs1_one
      have hone_val := hval _ hs1_mem
      have hone_in_l : BlockShape.one pre ∈ l₁ ++ l₂ := by
        rw [hsp_bb] at hs1_mem
        simp only [List.mem_append, List.mem_cons] at hs1_mem ⊢
        rcases hs1_mem with h | h | h
        · exact Or.inl h
        · cases h
        · exact Or.inr h
      obtain ⟨rest, hperm⟩ := perm_extract_two hsp_bb hone_in_l
      -- Notice every z ∈ rest is neither .one _ (by 1 ∈ listU) nor .bb L0 _ _ (by L0 ∈ listV)!
      have hrest_props : ∀ z ∈ rest, (∀ Ls, z ≠ BlockShape.one Ls) ∧
          (∀ v' Ls', z ≠ BlockShape.bb L0 v' Ls') ∧
          L0 ∉ listU z.toBlock ∧ L0 ∉ listV z.toBlock := by
        intro z hz
        have hz_l : z ∈ l₁ ++ l₂ := by
          have h1 : (BlockShape.bb L0 L0 suf :: BlockShape.one pre :: rest).Perm
              (BlockShape.bb L0 L0 suf :: (l₁ ++ l₂)) :=
            hperm.symm.trans (by rw [hsp_bb]; exact List.perm_middle)
          exact ((List.perm_cons _).mp h1).subset (List.mem_cons_of_mem _ hz)
        have hnoV := hno_other_V z hz_l
        have hnoU_L0 : L0 ∉ listU z.toBlock :=
          (hdisj_U hsp_bb).2 z hz_l L0 (by simp [BlockShape.toBlock, listU_bBlock])
        refine ⟨?_, ?_, hnoU_L0, hnoV⟩
        · intro Ls heq; subst heq
          -- 1 appears in both .one pre and .one Ls in rest -> contradicts hndU!
          have hnd_p : (listU ((BlockShape.bb L0 L0 suf :: BlockShape.one pre :: rest).map BlockShape.toBlock).flatten).Nodup :=
            (perm_listU_flatten hperm).nodup_iff.mp hndU
          simp only [List.map_cons, List.flatten_cons, listU_append] at hnd_p
          have hnd2 := (List.nodup_append.mp hnd_p).2.1
          have h1_rest : 1 ∈ listU (rest.map BlockShape.toBlock).flatten := by
            rw [listU_flatten, List.mem_flatten]
            exact ⟨listU (BlockShape.one Ls).toBlock,
              List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hz, rfl⟩, rfl⟩,
              by simp [BlockShape.toBlock, listU_oneBlock]⟩
          exact (List.nodup_append.mp hnd2).2.2 1 (by simp [BlockShape.toBlock, listU_oneBlock]) 1 h1_rest rfl
        · intro v' Ls' heq; subst heq
          exact hnoV (by simp [BlockShape.toBlock, listV_bBlock])
      have hfix : ∀ z ∈ rest, toggleFn shapes z = z := by
        intro z hz; rw [htoggle_eq]
        obtain ⟨h1, h2, _, _⟩ := hrest_props z hz
        cases z with
        | iso _ => rfl
        | one Ls => exact (h1 Ls rfl).elim
        | bb u' v' Ls' =>
          dsimp only; split_ifs with h
          · exact (h2 v' Ls' (by rw [h.1])).elim
          · rfl
      have hL0_not_pre : L0 ∉ pre := by
        have := hno_other_V (.one pre) hone_in_l
        intro hm; exact this (by simp [BlockShape.toBlock, listV_oneBlock, hm])
      have hfx : toggleFn shapes (.bb L0 L0 suf) = .iso (L0 - 1) := by rw [htoggle_eq]; simp
      have hfy : toggleFn shapes (.one pre) = .one (pre ++ [L0] ++ suf) := by rw [htoggle_eq]
      have hsp_perm : ((toggleFn shapes (.bb L0 L0 suf)).splits ++ (toggleFn shapes (.one pre)).splits).Perm
          ((BlockShape.bb L0 L0 suf).splits ++ (BlockShape.one pre).splits) := by
        rw [hfx, hfy]; simp only [BlockShape.splits, List.nil_append, List.append_assoc]
        have h1 : (pre ++ L0 :: suf).Perm (L0 :: (pre ++ suf)) := List.perm_middle
        have h2 : (suf ++ L0 :: pre).Perm (L0 :: (suf ++ pre)) := List.perm_middle
        simpa [List.append_assoc] using h1.trans ((List.Perm.cons L0 List.perm_append_comm).trans h2.symm)
      rw [show toggleFn shapes = toggleFn shapes from rfl]
      refine htwo (toggleFn shapes) (.bb L0 L0 suf) (.one pre) rest hperm hfix ?_ ?_ ?_ ?_ hsp_perm ?_ ?_ ?_ ?_
      · dsimp [BlockShape.valid]; rw [hfx]; dsimp [BlockShape.valid]; omega
      · rw [hfy]; intro L hL
        simp only [List.mem_append, List.mem_singleton] at hL
        rcases hL with (h | rfl) | h
        · exact hone_val L h
        · exact hL0_pp
        · exact hsuf_pp L h
      · rw [hfx, hfy]; simp only [BlockShape.toBlock, listU_isoBlock, listU_oneBlock, listU_bBlock]
        have h1 : ([L0 - 1] ++ 1 :: (pre ++ [L0] ++ suf)).Perm ((L0 - 1) :: 1 :: (pre ++ [L0] ++ suf)) := List.Perm.refl _
        have h2 : ((L0 - 1) :: (suf ++ [L0]) ++ 1 :: pre).Perm ((L0 - 1) :: 1 :: (suf ++ [L0] ++ pre)) := by
          simp only [List.cons_append, List.append_assoc]
          refine List.Perm.cons (L0 - 1) ?_
          simpa [List.append_assoc] using (List.perm_middle (l₁ := suf ++ [L0]) (a := 1) (l₂ := pre))
        refine h1.trans (List.Perm.cons (L0 - 1) (List.Perm.cons 1 ?_) |>.trans h2.symm)
        have ha : (pre ++ [L0] ++ suf).Perm (L0 :: (pre ++ suf)) := by simpa [List.append_assoc] using List.perm_middle
        have hb : (suf ++ [L0] ++ pre).Perm (L0 :: (suf ++ pre)) := by simpa [List.append_assoc] using List.perm_middle
        exact ha.trans ((List.Perm.cons L0 List.perm_append_comm).trans hb.symm)
      · rw [hfx, hfy]; simp only [BlockShape.toBlock, listV_isoBlock, listV_oneBlock, listV_bBlock]
        have ha : ([L0 - 1] ++ (pre ++ [L0] ++ suf ++ [1])).Perm ((L0 - 1) :: L0 :: (pre ++ suf ++ [1])) := by
          simp only [List.singleton_append, List.append_assoc]
          refine List.Perm.cons (L0 - 1) ?_
          exact List.perm_middle
        have hb : (L0 :: (suf ++ [L0 - 1]) ++ (pre ++ [1])).Perm ((L0 - 1) :: L0 :: (suf ++ pre ++ [1])) := by
          simp only [List.cons_append, List.append_assoc]
          have h1 : (L0 :: (suf ++ (L0 - 1) :: (pre ++ [1]))).Perm (L0 :: (L0 - 1) :: (suf ++ (pre ++ [1]))) :=
            List.Perm.cons L0 List.perm_middle
          exact h1.trans (by simpa [List.append_assoc] using List.Perm.swap (L0 - 1) L0 _)
        refine ha.trans ((List.Perm.cons (L0 - 1) (List.Perm.cons L0 ?_)).trans hb.symm)
        exact List.perm_append_comm.append_right [1]
      · rw [hfx]; simp only [BlockShape.toBlock]
        rw [slotParity_isoBlock_even hL0m_even, slotParity_bBlock hp hp_odd hL0_pp hL0_pp hsuf_pp]
      · rw [hfy]; simp only [BlockShape.toBlock]
        rw [slotParity_oneBlock hp_odd (fun L hL => by
          simp only [List.mem_append, List.mem_singleton] at hL
          rcases hL with (h | rfl) | h
          · exact hone_val L h
          · exact hL0_pp
          · exact hsuf_pp L h), slotParity_oneBlock hp_odd hone_val]
      · rw [hfx, hfy]; simp [BlockShape.innerCount]; omega
      · -- Involution check: toggleFn shapes' (f s) = s!
        set shapes' := shapes.map (toggleFn shapes)
        have hperm' := map_perm_of_fix_rest (toggleFn shapes) hperm hfix
        rw [hfx, hfy] at hperm'
        have hL0' : minNat (shapes'.map BlockShape.splits).flatten = L0 := by
          have hs_p : (shapes'.map BlockShape.splits).flatten.Perm (shapes.map BlockShape.splits).flatten := by
            have h1 := (hperm'.map BlockShape.splits).flatten
            have h2 := (hperm.map BlockShape.splits).flatten
            simp only [List.map_cons, List.flatten_cons, ← List.append_assoc] at h1 h2
            rw [← hfx, ← hfy] at h1
            exact h1.trans ((hsp_perm.append_right _).trans h2.symm)
          exact (minNat_perm hs_p).trans hL0_def.symm
        have hfind' : findStartBB L0 shapes' = none := by
          rw [findStartBB_none_iff]
          intro v' suf' hm
          have hmem := hperm'.subset hm
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · cases h
          · cases h
          · exact (hrest_props _ h).2.1 v' suf' rfl
        have hinner' : findInner L0 shapes' = some (none, suf) := by
          refine findInner_one_of_unique (hperm'.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
            hL0_not_pre ?_ ?_
          · intro Ls hLs _
            have hm := hperm'.subset hLs
            simp only [List.mem_cons] at hm
            rcases hm with h | h | h
            · cases h
            · cases h; rfl
            · exact ((hrest_props _ h).1 Ls rfl).elim
          · intro u' v' Ls hbb'
            have hm := hperm'.subset hbb'
            simp only [List.mem_cons] at hm
            rcases hm with h | h | h
            · cases h
            · cases h
            · intro hL0_in
              exact (hrest_props _ h).2.2.1 (by simp [BlockShape.toBlock, listU_bBlock, hL0_in])
        have htf' : toggleFn shapes' = fun s => match s with
            | .one Ls => match splitAt L0 Ls with
                         | some (pre', _) => .one pre'
                         | none => .one Ls
            | .iso c => if c = L0 - 1 then .bb L0 L0 suf else .iso c
            | _ => s := by
          unfold toggleFn; dsimp only; rw [hL0', hfind', hinner']
        intro s hs
        have hm := hperm.subset hs
        simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hm
        · rw [hfx, htf']; simp
        · rw [hfy, htf']; dsimp only; rw [splitAt_of_decomp hL0_not_pre]
        · rw [hfix s hm, htf']
          cases s with
          | iso c =>
            dsimp only; split_ifs with hc
            · subst hc
              have hz_l : BlockShape.iso (L0 - 1) ∈ l₁ ++ l₂ := by
                have h1 : (BlockShape.bb L0 L0 suf :: BlockShape.one pre :: rest).Perm
                    (BlockShape.bb L0 L0 suf :: (l₁ ++ l₂)) :=
                  hperm.symm.trans (by rw [hsp_bb]; exact List.perm_middle)
                exact ((List.perm_cons _).mp h1).subset (List.mem_cons_of_mem _ hm)
              exact (hno_other_L0m _ hz_l (by simp [BlockShape.toBlock, listU_isoBlock])).elim
            · rfl
          | one Ls => exact ((hrest_props _ hm).1 Ls rfl).elim
          | bb u' v' Ls' => rfl
    · -- CASE B2: Distinct bb L0 v suf (v ≠ L0) + bb u0 L0 pre (u0 ≠ L0)!
      have htoggle_eq : toggleFn shapes = fun s => match s with
          | .bb u' v' pre =>
            if u' = L0 then .iso (L0 - 1)
            else if v' = L0 then .bb u' v (pre ++ [L0] ++ suf)
            else .bb u' v' pre
          | _ => s := by
        unfold toggleFn; dsimp only; rw [← hL0_def, hfind]; simp [hvL0]
      -- Find the unique bb u0 L0 pre ∈ l₁ ++ l₂ (since L0 ∈ listU base)!
      obtain ⟨s2, hs2_mem, hL0_in_U⟩ := hex_in_U L0 (by omega) hL0_lt
      have hs2_in_l : s2 ∈ l₁ ++ l₂ := by
        rw [hsp_bb] at hs2_mem
        simp only [List.mem_append, List.mem_cons] at hs2_mem ⊢
        rcases hs2_mem with h | rfl | h
        · exact Or.inl h
        · exfalso
          rw [BlockShape.toBlock, listU_bBlock, List.mem_cons, List.mem_append, List.mem_singleton] at hL0_in_U
          rcases hL0_in_U with h | h | h
          · omega
          · have hndV_bb := (hdisj_V hsp_bb).1
            rw [BlockShape.toBlock, listV_bBlock, List.nodup_cons] at hndV_bb
            exact hndV_bb.1 (List.mem_append_left [v - 1] h)
          · exact hvL0 h.symm
        · exact Or.inr h
      have hs2_bb : ∃ u0 pre, s2 = BlockShape.bb u0 L0 pre := by
        have hs2v := hval s2 hs2_mem
        have hnoV := hno_other_V s2 hs2_in_l
        cases s2 with
        | iso c =>
          rw [BlockShape.toBlock, listU_isoBlock, List.mem_singleton] at hL0_in_U; subst hL0_in_U
          exact (hnoV (by simp [BlockShape.toBlock, listV_isoBlock])).elim
        | one Ls =>
          rw [BlockShape.toBlock, listU_oneBlock, List.mem_cons] at hL0_in_U
          rcases hL0_in_U with h | h
          · omega
          · exact (hnoV (by simp [BlockShape.toBlock, listV_oneBlock, h])).elim
        | bb u0 v0 pre =>
          rw [BlockShape.toBlock, listU_bBlock, List.mem_cons, List.mem_append, List.mem_singleton] at hL0_in_U
          rcases hL0_in_U with h | h | rfl
          · exact (hL0_pp.ne_sub_one hp hs2v.1 h).elim
          · exact (hnoV (by simp [BlockShape.toBlock, listV_bBlock, h])).elim
          · exact ⟨u0, pre, rfl⟩
      obtain ⟨u0, pre, rfl⟩ := hs2_bb
      have hbb2_val := hval _ hs2_mem
      have hu0_pp : IsOddPP p u0 := hbb2_val.1
      have hpre_pp : ∀ L ∈ pre, IsOddPP p L := hbb2_val.2.2
      have hu0_ne_L0 : u0 ≠ L0 := fun h =>
        hno_other_V (.bb u0 L0 pre) hs2_in_l (by simp [BlockShape.toBlock, listV_bBlock, h])
      obtain ⟨rest, hperm⟩ := perm_extract_two hsp_bb hs2_in_l
      have hrest_props : ∀ z ∈ rest,
          (∀ v' Ls', z ≠ BlockShape.bb L0 v' Ls') ∧
          (∀ u' Ls', z ≠ BlockShape.bb u' L0 Ls') ∧
          L0 ∉ listU z.toBlock ∧ L0 ∉ listV z.toBlock ∧ L0 - 1 ∉ listU z.toBlock := by
        intro z hz
        have hz_l : z ∈ l₁ ++ l₂ := by
          have h1 : (BlockShape.bb L0 v suf :: BlockShape.bb u0 L0 pre :: rest).Perm
              (BlockShape.bb L0 v suf :: (l₁ ++ l₂)) :=
            hperm.symm.trans (by rw [hsp_bb]; exact List.perm_middle)
          exact ((List.perm_cons _).mp h1).subset (List.mem_cons_of_mem _ hz)
        have hnoV := hno_other_V z hz_l
        have hnoL0m := hno_other_L0m z hz_l
        have hnoU : L0 ∉ listU z.toBlock := by
          intro hL0_z
          have hnd_p : (listU ((BlockShape.bb L0 v suf :: BlockShape.bb u0 L0 pre :: rest).map BlockShape.toBlock).flatten).Nodup :=
            (perm_listU_flatten hperm).nodup_iff.mp hndU
          simp only [List.map_cons, List.flatten_cons, listU_append] at hnd_p
          have hnd2 := (List.nodup_append.mp hnd_p).2.1
          have hL0_rest : L0 ∈ listU (rest.map BlockShape.toBlock).flatten := by
            rw [listU_flatten, List.mem_flatten]
            exact ⟨listU z.toBlock, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩, hL0_z⟩
          exact (List.nodup_append.mp hnd2).2.2 L0 (by simp [BlockShape.toBlock, listU_bBlock]) L0 hL0_rest rfl
        refine ⟨?_, ?_, hnoU, hnoV, hnoL0m⟩
        · intro v' Ls' heq; subst heq; exact hnoV (by simp [BlockShape.toBlock, listV_bBlock])
        · intro u' Ls' heq; subst heq; exact hnoU (by simp [BlockShape.toBlock, listU_bBlock])
      have hfix : ∀ z ∈ rest, toggleFn shapes z = z := by
        intro z hz; rw [htoggle_eq]
        obtain ⟨h1, h2, _, _, _⟩ := hrest_props z hz
        cases z with
        | iso _ => rfl
        | one _ => rfl
        | bb u' v' Ls' =>
          dsimp only; split_ifs with ha hb
          · exact (h1 v' Ls' (by rw [ha])).elim
          · exact (h2 u' Ls' (by rw [hb])).elim
          · rfl
      have hL0_not_pre : L0 ∉ pre := by
        have := hno_other_V (.bb u0 L0 pre) hs2_in_l
        intro hm; exact this (by simp [BlockShape.toBlock, listV_bBlock, hm])
      have hfx : toggleFn shapes (.bb L0 v suf) = .iso (L0 - 1) := by rw [htoggle_eq]; simp
      have hfy : toggleFn shapes (.bb u0 L0 pre) = .bb u0 v (pre ++ [L0] ++ suf) := by
        rw [htoggle_eq]; simp [hu0_ne_L0]
      have hsp_perm : ((toggleFn shapes (.bb L0 v suf)).splits ++ (toggleFn shapes (.bb u0 L0 pre)).splits).Perm
          ((BlockShape.bb L0 v suf).splits ++ (BlockShape.bb u0 L0 pre).splits) := by
        rw [hfx, hfy]; simp only [BlockShape.splits, List.nil_append, List.append_assoc]
        have ha : (pre ++ L0 :: (suf ++ [v])).Perm (L0 :: (pre ++ (suf ++ [v]))) := List.perm_middle
        have hb : (suf ++ v :: (pre ++ [L0])).Perm (L0 :: (suf ++ v :: pre)) := by
          have h1 : (suf ++ (v :: pre ++ [L0])).Perm ((suf ++ v :: pre) ++ [L0]) := by simp [List.append_assoc]
          have h2 : ((suf ++ v :: pre) ++ [L0]).Perm (L0 :: (suf ++ v :: pre)) := List.perm_append_singleton _ _
          simpa [List.append_assoc] using h1.trans h2
        refine ha.trans ((List.Perm.cons L0 ?_).trans hb.symm)
        have hc : (pre ++ (suf ++ [v])).Perm (v :: (pre ++ suf)) := by
          have h1 : (pre ++ (suf ++ [v])).Perm ((pre ++ suf) ++ [v]) := by simp [List.append_assoc]
          exact h1.trans (List.perm_append_singleton _ _)
        have hd : (suf ++ v :: pre).Perm (v :: (suf ++ pre)) := List.perm_middle
        exact hc.trans ((List.Perm.cons v List.perm_append_comm).trans hd.symm)
      refine htwo (toggleFn shapes) (.bb L0 v suf) (.bb u0 L0 pre) rest hperm hfix ?_ ?_ ?_ ?_ hsp_perm ?_ ?_ ?_ ?_
      · rw [hfx]; dsimp [BlockShape.valid]; omega
      · rw [hfy]; refine ⟨hu0_pp, hv_pp, fun L hL => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hL
        rcases hL with (h | rfl) | h
        · exact hpre_pp L h
        · exact hL0_pp
        · exact hsuf_pp L h
      · rw [hfx, hfy]; simp only [BlockShape.toBlock, listU_isoBlock, listU_bBlock]
        simp only [List.singleton_append, List.cons_append, List.append_assoc]
        refine List.Perm.cons (L0 - 1) ?_
        have h1 : ((u0 - 1) :: (pre ++ L0 :: (suf ++ [v]))).Perm ((u0 - 1) :: L0 :: (pre ++ (suf ++ [v]))) :=
          List.Perm.cons (u0 - 1) List.perm_middle
        have h2 : (suf ++ v :: (u0 - 1) :: (pre ++ [L0])).Perm ((u0 - 1) :: L0 :: (suf ++ v :: pre)) := by
          have ha : (suf ++ v :: (u0 - 1) :: (pre ++ [L0])).Perm ((u0 - 1) :: (suf ++ v :: (pre ++ [L0]))) := by
            have : suf ++ v :: (u0 - 1) :: (pre ++ [L0]) = (suf ++ [v]) ++ (u0 - 1) :: (pre ++ [L0]) := by simp
            rw [this]; exact List.perm_middle.trans (by simp)
          refine ha.trans (List.Perm.cons (u0 - 1) ?_)
          have hb : (suf ++ v :: (pre ++ [L0])).Perm ((suf ++ v :: pre) ++ [L0]) := by simp [List.append_assoc]
          exact hb.trans (List.perm_append_singleton _ _)
        refine h1.trans ((List.Perm.cons (u0 - 1) (List.Perm.cons L0 ?_)).trans h2.symm)
        have hc : (pre ++ (suf ++ [v])).Perm (v :: (pre ++ suf)) := by
          have : pre ++ (suf ++ [v]) = (pre ++ suf) ++ [v] := by simp [List.append_assoc]
          rw [this]; exact List.perm_append_singleton _ _
        exact hc.trans ((List.Perm.cons v List.perm_append_comm).trans List.perm_middle.symm)
      · rw [hfx, hfy]; simp only [BlockShape.toBlock, listV_isoBlock, listV_bBlock]
        simp only [List.singleton_append, List.cons_append, List.append_assoc]
        have h1 : ((L0 - 1) :: u0 :: (pre ++ L0 :: (suf ++ [v - 1]))).Perm
            ((L0 - 1) :: L0 :: u0 :: (pre ++ (suf ++ [v - 1]))) := by
          refine List.Perm.cons (L0 - 1) ?_
          have : u0 :: (pre ++ L0 :: (suf ++ [v - 1])) = (u0 :: pre) ++ L0 :: (suf ++ [v - 1]) := rfl
          rw [this]; exact List.perm_middle
        have h2 : (L0 :: (suf ++ (v - 1) :: u0 :: (pre ++ [L0 - 1]))).Perm
            ((L0 - 1) :: L0 :: u0 :: (suf ++ (v - 1) :: pre)) := by
          have ha : (L0 :: (suf ++ (v - 1) :: u0 :: (pre ++ [L0 - 1]))).Perm
              ((L0 - 1) :: L0 :: (suf ++ (v - 1) :: u0 :: pre)) := by
            have : L0 :: (suf ++ (v - 1) :: u0 :: (pre ++ [L0 - 1])) =
                (L0 :: (suf ++ (v - 1) :: u0 :: pre)) ++ [L0 - 1] := by simp [List.append_assoc]
            rw [this]; exact List.perm_append_singleton _ _
          refine ha.trans (List.Perm.cons (L0 - 1) (List.Perm.cons L0 ?_))
          have : suf ++ (v - 1) :: u0 :: pre = (suf ++ [v - 1]) ++ u0 :: pre := by simp
          rw [this]; exact List.perm_middle.trans (by simp)
        refine h1.trans ((List.Perm.cons (L0 - 1) (List.Perm.cons L0 (List.Perm.cons u0 ?_))).trans h2.symm)
        have hc : (pre ++ (suf ++ [v - 1])).Perm ((v - 1) :: (pre ++ suf)) := by
          have : pre ++ (suf ++ [v - 1]) = (pre ++ suf) ++ [v - 1] := by simp [List.append_assoc]
          rw [this]; exact List.perm_append_singleton _ _
        exact hc.trans ((List.Perm.cons (v - 1) List.perm_append_comm).trans List.perm_middle.symm)
      · rw [hfx]; simp only [BlockShape.toBlock]
        rw [slotParity_isoBlock_even hL0m_even, slotParity_bBlock hp hp_odd hL0_pp hv_pp hsuf_pp]
      · rw [hfy]; simp only [BlockShape.toBlock]
        rw [slotParity_bBlock hp hp_odd hu0_pp hv_pp (fun L hL => by
          simp only [List.mem_append, List.mem_singleton] at hL
          rcases hL with (h | rfl) | h
          · exact hpre_pp L h
          · exact hL0_pp
          · exact hsuf_pp L h), slotParity_bBlock hp hp_odd hu0_pp hL0_pp hpre_pp]
      · rw [hfx, hfy]; simp [BlockShape.innerCount]; omega
      · set shapes' := shapes.map (toggleFn shapes)
        have hperm' := map_perm_of_fix_rest (toggleFn shapes) hperm hfix
        rw [hfx, hfy] at hperm'
        have hL0' : minNat (shapes'.map BlockShape.splits).flatten = L0 := by
          have hs_p : (shapes'.map BlockShape.splits).flatten.Perm (shapes.map BlockShape.splits).flatten := by
            have h1 := (hperm'.map BlockShape.splits).flatten
            have h2 := (hperm.map BlockShape.splits).flatten
            simp only [List.map_cons, List.flatten_cons, ← List.append_assoc] at h1 h2
            rw [← hfx, ← hfy] at h1
            exact h1.trans ((hsp_perm.append_right _).trans h2.symm)
          exact (minNat_perm hs_p).trans hL0_def.symm
        have hfind' : findStartBB L0 shapes' = none := by
          rw [findStartBB_none_iff]
          intro v' suf' hm
          have hmem := hperm'.subset hm
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · cases h
          · cases h; exact hu0_ne_L0 rfl
          · exact (hrest_props _ h).1 v' suf' rfl
        have hinner' : findInner L0 shapes' = some (some v, suf) := by
          refine findInner_bb_of_unique (hperm'.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
            hL0_not_pre ?_ ?_
          · intro Ls hLs hL0_in
            have hm := hperm'.subset hLs
            simp only [List.mem_cons] at hm
            rcases hm with h | h | h
            · cases h
            · cases h
            · exact (hrest_props _ h).2.2.1 (by simp [BlockShape.toBlock, listU_oneBlock, hL0_in])
          · intro u' v' Ls hbb' hL0_in
            have hm := hperm'.subset hbb'
            simp only [List.mem_cons] at hm
            rcases hm with h | h | h
            · cases h
            · cases h; exact ⟨rfl, rfl⟩
            · exact ((hrest_props _ h).2.2.1 (by simp [BlockShape.toBlock, listU_bBlock, hL0_in])).elim
        have htf' : toggleFn shapes' = fun s => match s with
            | .bb u' v' Ls => match splitAt L0 Ls with
                              | some (pre', _) => .bb u' L0 pre'
                              | none => .bb u' v' Ls
            | .iso c => if c = L0 - 1 then .bb L0 v suf else .iso c
            | _ => s := by
          unfold toggleFn; dsimp only; rw [hL0', hfind', hinner']
        intro s hs
        have hm := hperm.subset hs
        simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hm
        · rw [hfx, htf']; simp
        · rw [hfy, htf']; dsimp only; rw [splitAt_of_decomp hL0_not_pre]
        · rw [hfix s hm, htf']
          cases s with
          | iso c =>
            dsimp only; split_ifs with hc
            · subst hc
              exact ((hrest_props _ hm).2.2.2.2 (by simp [BlockShape.toBlock, listU_isoBlock])).elim
            · rfl
          | one _ => rfl
          | bb u' v' Ls' =>
            dsimp only
            have hnot : L0 ∉ Ls' := fun h =>
              (hrest_props _ hm).2.2.1 (by simp [BlockShape.toBlock, listU_bBlock, h])
            rw [splitAt_none_of_not_mem hnot]
  | none =>
    -- CASE A: findStartBB L0 shapes = none!
    have hno_start : ∀ v suf, BlockShape.bb L0 v suf ∉ shapes := findStartBB_none_iff.mp hfind
    -- First, iso (L0 - 1) ∈ shapes!
    obtain ⟨siso, hiso_mem, hL0m_in⟩ := hex_in_U (L0 - 1) (by omega) (by omega)
    have hiso_eq : siso = BlockShape.iso (L0 - 1) := by
      have hsv := hval siso hiso_mem
      cases siso with
      | iso c =>
        rw [BlockShape.toBlock, listU_isoBlock, List.mem_singleton] at hL0m_in; rw [hL0m_in]
      | one Ls =>
        rw [BlockShape.toBlock, listU_oneBlock, List.mem_cons] at hL0m_in
        rcases hL0m_in with h | h
        · omega
        · obtain ⟨a, ha⟩ := hL0m_even; obtain ⟨b, hb⟩ := (hsv (L0 - 1) h).odd hp_odd; omega
      | bb u v Ls =>
        rw [BlockShape.toBlock, listU_bBlock, List.mem_cons, List.mem_append, List.mem_singleton] at hL0m_in
        rcases hL0m_in with h | h | h
        · have hu3 := hsv.1.ge_three hp hp_odd
          have huL0 : u = L0 := by omega
          subst huL0; exact (hno_start v Ls hiso_mem).elim
        · obtain ⟨a, ha⟩ := hL0m_even; obtain ⟨b, hb⟩ := (hsv.2.2 (L0 - 1) h).odd hp_odd; omega
        · obtain ⟨a, ha⟩ := hL0m_even; obtain ⟨b, hb⟩ := hsv.2.1.odd hp_odd; omega
    subst hiso_eq
    obtain ⟨l₁, l₂, hsp_iso⟩ := List.append_of_mem hiso_mem
    have hno_other_L0m : ∀ q ∈ l₁ ++ l₂, L0 - 1 ∉ listU q.toBlock := fun q hq =>
      (hdisj_U hsp_iso).2 q hq (L0 - 1) (by simp [BlockShape.toBlock, listU_isoBlock])
    -- Second, L0 ∈ splits of some s_in ∈ shapes; show L0 ∈ Ls of either .one Ls or .bb u v Ls!
    have hL0_inner : (∃ Ls, BlockShape.one Ls ∈ shapes ∧ L0 ∈ Ls) ∨
        (∃ u v Ls, BlockShape.bb u v Ls ∈ shapes ∧ L0 ∈ Ls) := by
      have hm := hL0_mem; rw [List.mem_flatten] at hm
      obtain ⟨sp, hsp, hL0_sp⟩ := hm
      rw [List.mem_map] at hsp; obtain ⟨s, hs, rfl⟩ := hsp
      cases s with
      | iso _ => simp [BlockShape.splits] at hL0_sp
      | one Ls => exact Or.inl ⟨Ls, hs, hL0_sp⟩
      | bb u v Ls =>
        simp only [BlockShape.splits, List.mem_append, List.mem_singleton] at hL0_sp
        rcases hL0_sp with h | rfl
        · exact Or.inr ⟨u, v, Ls, hs, h⟩
        · -- L0 = v of bb u L0 Ls -> then L0 ∈ listV of some block -> forces bb L0 v' Ls' ∈ shapes!
          exfalso
          obtain ⟨m₁, m₂, hsp_b⟩ := List.append_of_mem hs
          obtain ⟨q, hq, hL0_V⟩ := hex_in_V L0 (by omega) hL0_lt
          have hqv := hval q hq
          cases q with
          | iso c =>
            rw [BlockShape.toBlock, listV_isoBlock, List.mem_singleton] at hL0_V; subst hL0_V
            have hq_l : BlockShape.iso L0 ∈ m₁ ++ m₂ := by
              rw [hsp_b] at hq; simp only [List.mem_append, List.mem_cons] at hq ⊢
              rcases hq with h | h | h
              · exact Or.inl h
              · cases h
              · exact Or.inr h
            exact (hdisj_U hsp_b).2 (.iso L0) hq_l L0 (by simp [BlockShape.toBlock, listU_bBlock])
              (by simp [BlockShape.toBlock, listU_isoBlock])
          | one Ls' =>
            rw [BlockShape.toBlock, listV_oneBlock, List.mem_append, List.mem_singleton] at hL0_V
            rcases hL0_V with h | h
            · have hq_l : BlockShape.one Ls' ∈ m₁ ++ m₂ := by
                rw [hsp_b] at hq; simp only [List.mem_append, List.mem_cons] at hq ⊢
                rcases hq with h' | h' | h'
                · exact Or.inl h'
                · cases h'
                · exact Or.inr h'
              exact (hdisj_U hsp_b).2 (.one Ls') hq_l L0 (by simp [BlockShape.toBlock, listU_bBlock])
                (by simp [BlockShape.toBlock, listU_oneBlock, h])
            · omega
          | bb u' v' Ls' =>
            rw [BlockShape.toBlock, listV_bBlock, List.mem_cons, List.mem_append, List.mem_singleton] at hL0_V
            rcases hL0_V with rfl | h | h
            · exact hno_start v' Ls' hq
            · obtain ⟨m₁', m₂', hsp_b'⟩ := List.append_of_mem hq
              by_cases hsame : m₁'.length = m₁.length
              · have heq_sh : BlockShape.bb u' v' Ls' = BlockShape.bb u L0 Ls := by
                  have hcat := hsp_b.symm.trans hsp_b'
                  have hm1 : m₁ = m₁' := by
                    have h1 := congrArg (List.take m₁.length) hcat
                    simpa [List.take_left, List.take_left', hsame] using h1
                  subst hm1; exact (List.cons.inj (List.append_cancel_left hcat)).1.symm
                cases heq_sh
                have hnd_u := (hdisj_U hsp_b).1
                rw [BlockShape.toBlock, listU_bBlock, List.nodup_cons] at hnd_u
                exact (List.nodup_append.mp hnd_u.2).2.2 L0 h L0 List.mem_cons_self rfl
              · have hq_l := mem_append_of_eq_append_ne_len (hsp_b'.symm.trans hsp_b) hsame
                exact (hdisj_U hsp_b).2 (.bb u' v' Ls') hq_l L0
                  (by simp [BlockShape.toBlock, listU_bBlock])
                  (by simp [BlockShape.toBlock, listU_bBlock, h])
            · exact hL0_pp.ne_sub_one hp hqv.2.1 h
    rcases hL0_inner with ⟨Ls, hone_mem, hL0_Ls⟩ | ⟨u0, v0, Ls, hbb_mem, hL0_Ls⟩
    · -- CASE A1: L0 ∈ Ls of .one Ls + .iso (L0 - 1)!
      obtain ⟨⟨pre, suf⟩, hsat⟩ := Option.isSome_iff_exists.mp (splitAt_isSome_of_mem hL0_Ls)
      obtain ⟨rfl, hL0_not_pre⟩ := splitAt_spec hsat
      have hone_val := hval _ hone_mem
      have hpre_pp : ∀ L ∈ pre, IsOddPP p L := fun L hL => hone_val L (by simp [hL])
      have hsuf_pp : ∀ L ∈ suf, IsOddPP p L := fun L hL => hone_val L (by simp [hL])
      have hone_in_l : BlockShape.one (pre ++ [L0] ++ suf) ∈ l₁ ++ l₂ := by
        rw [hsp_iso] at hone_mem; simp only [List.mem_append, List.mem_cons] at hone_mem ⊢
        rcases hone_mem with h | h | h
        · exact Or.inl h
        · cases h
        · exact Or.inr h
      obtain ⟨rest, hperm⟩ := perm_extract_two hsp_iso hone_in_l
      have hrest_props : ∀ z ∈ rest, (∀ Ls', z ≠ BlockShape.one Ls') ∧
          z ≠ BlockShape.iso (L0 - 1) ∧ L0 ∉ listU z.toBlock ∧ L0 ∉ listV z.toBlock := by
        intro z hz
        have hz_l : z ∈ l₁ ++ l₂ := by
          have h1 : (BlockShape.iso (L0 - 1) :: BlockShape.one (pre ++ [L0] ++ suf) :: rest).Perm
              (BlockShape.iso (L0 - 1) :: (l₁ ++ l₂)) :=
            hperm.symm.trans (by rw [hsp_iso]; exact List.perm_middle)
          exact ((List.perm_cons _).mp h1).subset (List.mem_cons_of_mem _ hz)
        have hnoU_rest : ∀ x ∈ listU (BlockShape.one (pre ++ [L0] ++ suf)).toBlock, x ∉ listU z.toBlock := by
          intro x hx hxz
          have hnd_p : (listU ((BlockShape.iso (L0 - 1) :: BlockShape.one (pre ++ [L0] ++ suf) :: rest).map BlockShape.toBlock).flatten).Nodup :=
            (perm_listU_flatten hperm).nodup_iff.mp hndU
          simp only [List.map_cons, List.flatten_cons, listU_append] at hnd_p
          have hnd2 := (List.nodup_append.mp hnd_p).2.1
          have hx_r : x ∈ listU (rest.map BlockShape.toBlock).flatten := by
            rw [listU_flatten, List.mem_flatten]
            exact ⟨listU z.toBlock, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩, hxz⟩
          exact (List.nodup_append.mp hnd2).2.2 x hx x hx_r rfl
        have hnoV_rest : ∀ y ∈ listV (BlockShape.one (pre ++ [L0] ++ suf)).toBlock, y ∉ listV z.toBlock := by
          intro y hy hyz
          have hnd_p : (listV ((BlockShape.iso (L0 - 1) :: BlockShape.one (pre ++ [L0] ++ suf) :: rest).map BlockShape.toBlock).flatten).Nodup :=
            (perm_listV_flatten hperm).nodup_iff.mp hndV
          simp only [List.map_cons, List.flatten_cons, listV_append] at hnd_p
          have hnd2 := (List.nodup_append.mp hnd_p).2.1
          have hy_r : y ∈ listV (rest.map BlockShape.toBlock).flatten := by
            rw [listV_flatten, List.mem_flatten]
            exact ⟨listV z.toBlock, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩, hyz⟩
          exact (List.nodup_append.mp hnd2).2.2 y hy y hy_r rfl
        refine ⟨?_, ?_, hnoU_rest L0 (by simp [BlockShape.toBlock, listU_oneBlock]),
          hnoV_rest L0 (by simp [BlockShape.toBlock, listV_oneBlock])⟩
        · intro Ls' heq; subst heq
          exact hnoU_rest 1 (by simp [BlockShape.toBlock, listU_oneBlock]) (by simp [BlockShape.toBlock, listU_oneBlock])
        · intro heq; subst heq
          exact hno_other_L0m _ hz_l (by simp [BlockShape.toBlock, listU_isoBlock])
      have hinner : findInner L0 shapes = some (none, suf) := by
        refine findInner_one_of_unique hone_mem hL0_not_pre ?_ ?_
        · intro Ls' hLs' _
          have hm := hperm.subset hLs'; simp only [List.mem_cons] at hm
          rcases hm with h | h | h
          · cases h
          · cases h; rfl
          · exact ((hrest_props _ h).1 Ls' rfl).elim
        · intro u' v' Ls' hbb' hL0_in
          have hm := hperm.subset hbb'; simp only [List.mem_cons] at hm
          rcases hm with h | h | h
          · cases h
          · cases h
          · exact (hrest_props _ h).2.2.1 (by simp [BlockShape.toBlock, listU_bBlock, hL0_in])
      have htoggle_eq : toggleFn shapes = fun s => match s with
          | .one Ls' => match splitAt L0 Ls' with
                        | some (pre', _) => .one pre'
                        | none => .one Ls'
          | .iso c => if c = L0 - 1 then .bb L0 L0 suf else .iso c
          | _ => s := by
        unfold toggleFn; dsimp only; rw [← hL0_def, hfind, hinner]
      have hfix : ∀ z ∈ rest, toggleFn shapes z = z := by
        intro z hz; rw [htoggle_eq]
        obtain ⟨h1, h2, _, _⟩ := hrest_props z hz
        cases z with
        | iso c =>
          dsimp only
          split_ifs with hc
          · exact (h2 (by rw [hc])).elim
          · rfl
        | one Ls' => exact (h1 Ls' rfl).elim
        | bb _ _ _ => rfl
      have hfx : toggleFn shapes (.iso (L0 - 1)) = .bb L0 L0 suf := by rw [htoggle_eq]; simp
      have hfy : toggleFn shapes (.one (pre ++ [L0] ++ suf)) = .one pre := by
        rw [htoggle_eq]; dsimp only; rw [splitAt_of_decomp hL0_not_pre]
      have hsp_perm : ((toggleFn shapes (.iso (L0 - 1))).splits ++ (toggleFn shapes (.one (pre ++ [L0] ++ suf))).splits).Perm
          ((BlockShape.iso (L0 - 1)).splits ++ (BlockShape.one (pre ++ [L0] ++ suf)).splits) := by
        rw [hfx, hfy]; simp only [BlockShape.splits, List.nil_append, List.append_assoc]
        have h1 : (suf ++ L0 :: pre).Perm (L0 :: (suf ++ pre)) := List.perm_middle
        have h2 : (pre ++ L0 :: suf).Perm (L0 :: (pre ++ suf)) := List.perm_middle
        exact h1.trans ((List.Perm.cons L0 List.perm_append_comm).trans h2.symm)
      refine htwo (toggleFn shapes) (.iso (L0 - 1)) (.one (pre ++ [L0] ++ suf)) rest hperm hfix ?_ ?_ ?_ ?_ hsp_perm ?_ ?_ ?_ ?_
      · rw [hfx]; exact ⟨hL0_pp, hL0_pp, hsuf_pp⟩
      · rw [hfy]; exact hpre_pp
      · rw [hfx, hfy]; simp only [BlockShape.toBlock, listU_isoBlock, listU_oneBlock, listU_bBlock]
        simp only [List.singleton_append, List.cons_append, List.append_assoc]
        refine List.Perm.cons (L0 - 1) ?_
        have h1 : (suf ++ L0 :: 1 :: pre).Perm (1 :: L0 :: (suf ++ pre)) := by
          have ha : (suf ++ L0 :: 1 :: pre).Perm (1 :: (suf ++ L0 :: pre)) := by
            have : suf ++ L0 :: 1 :: pre = (suf ++ [L0]) ++ 1 :: pre := by simp
            rw [this]; exact List.perm_middle.trans (by simp)
          exact ha.trans (List.Perm.cons 1 List.perm_middle)
        refine h1.trans (List.Perm.cons 1 ?_)
        exact (List.Perm.cons L0 List.perm_append_comm).trans List.perm_middle.symm
      · rw [hfx, hfy]; simp only [BlockShape.toBlock, listV_isoBlock, listV_oneBlock, listV_bBlock]
        simp only [List.singleton_append, List.cons_append, List.append_assoc]
        have h1 : (L0 :: (suf ++ (L0 - 1) :: (pre ++ [1]))).Perm ((L0 - 1) :: L0 :: (suf ++ pre ++ [1])) := by
          have ha := List.Perm.cons L0 (List.perm_middle (l₁ := suf) (a := L0 - 1) (l₂ := pre ++ [1]))
          exact ha.trans (by simpa [List.append_assoc] using List.Perm.swap (L0 - 1) L0 _)
        have h2 : ((L0 - 1) :: (pre ++ L0 :: (suf ++ [1]))).Perm ((L0 - 1) :: L0 :: (pre ++ suf ++ [1])) := by
          refine List.Perm.cons (L0 - 1) ?_
          simpa [List.append_assoc] using (List.perm_middle (l₁ := pre) (a := L0) (l₂ := suf ++ [1]))
        exact h1.trans ((List.Perm.cons (L0 - 1) (List.Perm.cons L0 (List.perm_append_comm.append_right [1]))).trans h2.symm)
      · rw [hfx]; simp only [BlockShape.toBlock]
        rw [slotParity_bBlock hp hp_odd hL0_pp hL0_pp hsuf_pp, slotParity_isoBlock_even hL0m_even]
      · rw [hfy]; simp only [BlockShape.toBlock]
        rw [slotParity_oneBlock hp_odd hpre_pp, slotParity_oneBlock hp_odd hone_val]
      · rw [hfx, hfy]; simp [BlockShape.innerCount]; omega
      · set shapes' := shapes.map (toggleFn shapes)
        have hperm' := map_perm_of_fix_rest (toggleFn shapes) hperm hfix
        rw [hfx, hfy] at hperm'
        have hL0' : minNat (shapes'.map BlockShape.splits).flatten = L0 := by
          have hs_p : (shapes'.map BlockShape.splits).flatten.Perm (shapes.map BlockShape.splits).flatten := by
            have h1 := (hperm'.map BlockShape.splits).flatten
            have h2 := (hperm.map BlockShape.splits).flatten
            simp only [List.map_cons, List.flatten_cons, ← List.append_assoc] at h1 h2
            rw [← hfx, ← hfy] at h1
            exact h1.trans ((hsp_perm.append_right _).trans h2.symm)
          exact (minNat_perm hs_p).trans hL0_def.symm
        have hfind' : findStartBB L0 shapes' = some (L0, suf) := by
          refine findStartBB_eq_some_of_unique (hperm'.symm.subset List.mem_cons_self) ?_
          intro v' suf' hm
          have hmem := hperm'.subset hm; simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · cases h; exact ⟨rfl, rfl⟩
          · cases h
          · exact ((hrest_props _ h).2.2.2 (by simp [BlockShape.toBlock, listV_bBlock])).elim
        have htf' : toggleFn shapes' = fun s => match s with
            | .one pre' => .one (pre' ++ [L0] ++ suf)
            | .bb u' v' Ls' => if u' = L0 ∧ v' = L0 then .iso (L0 - 1) else .bb u' v' Ls'
            | _ => s := by
          unfold toggleFn; dsimp only; rw [hL0', hfind']; simp
        intro s hs
        have hm := hperm.subset hs; simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hm
        · rw [hfx, htf']; simp
        · rw [hfy, htf']
        · rw [hfix s hm, htf']
          cases s with
          | iso _ => rfl
          | one Ls' => exact ((hrest_props _ hm).1 Ls' rfl).elim
          | bb u' v' Ls' =>
            dsimp only; split_ifs with h
            · exact ((hrest_props _ hm).2.2.2 (by simp [BlockShape.toBlock, listV_bBlock, h.1])).elim
            · rfl
    · -- CASE A2: L0 ∈ Ls of .bb u0 v0 Ls + .iso (L0 - 1)!
      obtain ⟨⟨pre, suf⟩, hsat⟩ := Option.isSome_iff_exists.mp (splitAt_isSome_of_mem hL0_Ls)
      obtain ⟨rfl, hL0_not_pre⟩ := splitAt_spec hsat
      have hbb_val := hval _ hbb_mem
      have hu0_pp : IsOddPP p u0 := hbb_val.1
      have hv0_pp : IsOddPP p v0 := hbb_val.2.1
      have hpre_pp : ∀ L ∈ pre, IsOddPP p L := fun L hL => hbb_val.2.2 L (by simp [hL])
      have hsuf_pp : ∀ L ∈ suf, IsOddPP p L := fun L hL => hbb_val.2.2 L (by simp [hL])
      have hu0_ne_L0 : u0 ≠ L0 := fun h => by subst h; exact hno_start v0 (pre ++ [L0] ++ suf) hbb_mem
      have hv0_ne_L0 : v0 ≠ L0 := by
        intro h; subst h
        obtain ⟨m₁, m₂, hsp_b⟩ := List.append_of_mem hbb_mem
        have hnd_u := (hdisj_U hsp_b).1
        rw [BlockShape.toBlock, listU_bBlock, List.nodup_cons] at hnd_u
        exact (List.nodup_append.mp hnd_u.2).2.2 L0 (by simp) L0 List.mem_cons_self rfl
      have hbb_in_l : BlockShape.bb u0 v0 (pre ++ [L0] ++ suf) ∈ l₁ ++ l₂ := by
        rw [hsp_iso] at hbb_mem; simp only [List.mem_append, List.mem_cons] at hbb_mem ⊢
        rcases hbb_mem with h | h | h
        · exact Or.inl h
        · cases h
        · exact Or.inr h
      obtain ⟨rest, hperm⟩ := perm_extract_two hsp_iso hbb_in_l
      have hrest_props : ∀ z ∈ rest, z ≠ BlockShape.iso (L0 - 1) ∧
          L0 ∉ listU z.toBlock ∧ L0 ∉ listV z.toBlock := by
        intro z hz
        have hz_l : z ∈ l₁ ++ l₂ := by
          have h1 : (BlockShape.iso (L0 - 1) :: BlockShape.bb u0 v0 (pre ++ [L0] ++ suf) :: rest).Perm
              (BlockShape.iso (L0 - 1) :: (l₁ ++ l₂)) :=
            hperm.symm.trans (by rw [hsp_iso]; exact List.perm_middle)
          exact ((List.perm_cons _).mp h1).subset (List.mem_cons_of_mem _ hz)
        have hnoU : L0 ∉ listU z.toBlock := by
          intro hxz
          have hnd_p : (listU ((BlockShape.iso (L0 - 1) :: BlockShape.bb u0 v0 (pre ++ [L0] ++ suf) :: rest).map BlockShape.toBlock).flatten).Nodup :=
            (perm_listU_flatten hperm).nodup_iff.mp hndU
          simp only [List.map_cons, List.flatten_cons, listU_append] at hnd_p
          have hnd2 := (List.nodup_append.mp hnd_p).2.1
          have hx_r : L0 ∈ listU (rest.map BlockShape.toBlock).flatten := by
            rw [listU_flatten, List.mem_flatten]
            exact ⟨listU z.toBlock, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩, hxz⟩
          exact (List.nodup_append.mp hnd2).2.2 L0 (by simp [BlockShape.toBlock, listU_bBlock]) L0 hx_r rfl
        have hnoV : L0 ∉ listV z.toBlock := by
          intro hyz
          have hnd_p : (listV ((BlockShape.iso (L0 - 1) :: BlockShape.bb u0 v0 (pre ++ [L0] ++ suf) :: rest).map BlockShape.toBlock).flatten).Nodup :=
            (perm_listV_flatten hperm).nodup_iff.mp hndV
          simp only [List.map_cons, List.flatten_cons, listV_append] at hnd_p
          have hnd2 := (List.nodup_append.mp hnd_p).2.1
          have hy_r : L0 ∈ listV (rest.map BlockShape.toBlock).flatten := by
            rw [listV_flatten, List.mem_flatten]
            exact ⟨listV z.toBlock, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩, hyz⟩
          exact (List.nodup_append.mp hnd2).2.2 L0 (by simp [BlockShape.toBlock, listV_bBlock]) L0 hy_r rfl
        exact ⟨fun heq => hno_other_L0m _ (heq ▸ hz_l) (by simp [BlockShape.toBlock, listU_isoBlock]), hnoU, hnoV⟩
      have hinner : findInner L0 shapes = some (some v0, suf) := by
        refine findInner_bb_of_unique hbb_mem hL0_not_pre ?_ ?_
        · intro Ls' hLs' hL0_in
          have hm := hperm.subset hLs'; simp only [List.mem_cons] at hm
          rcases hm with h | h | h
          · cases h
          · cases h
          · exact (hrest_props _ h).2.1 (by simp [BlockShape.toBlock, listU_oneBlock, hL0_in])
        · intro u' v' Ls' hbb' hL0_in
          have hm := hperm.subset hbb'; simp only [List.mem_cons] at hm
          rcases hm with h | h | h
          · cases h
          · cases h; exact ⟨rfl, rfl⟩
          · exact ((hrest_props _ h).2.1 (by simp [BlockShape.toBlock, listU_bBlock, hL0_in])).elim
      have htoggle_eq : toggleFn shapes = fun s => match s with
          | .bb u' v' Ls' => match splitAt L0 Ls' with
                             | some (pre', _) => .bb u' L0 pre'
                             | none => .bb u' v' Ls'
          | .iso c => if c = L0 - 1 then .bb L0 v0 suf else .iso c
          | _ => s := by
        unfold toggleFn; dsimp only; rw [← hL0_def, hfind, hinner]
      have hfix : ∀ z ∈ rest, toggleFn shapes z = z := by
        intro z hz; rw [htoggle_eq]
        obtain ⟨h1, hnoU, _⟩ := hrest_props z hz
        cases z with
        | iso c =>
          dsimp only
          split_ifs with hc
          · exact (h1 (by rw [hc])).elim
          · rfl
        | one _ => rfl
        | bb u' v' Ls' =>
          dsimp only
          have hnot : L0 ∉ Ls' := fun h => hnoU (by simp [BlockShape.toBlock, listU_bBlock, h])
          rw [splitAt_none_of_not_mem hnot]
      have hfx : toggleFn shapes (.iso (L0 - 1)) = .bb L0 v0 suf := by rw [htoggle_eq]; simp
      have hfy : toggleFn shapes (.bb u0 v0 (pre ++ [L0] ++ suf)) = .bb u0 L0 pre := by
        rw [htoggle_eq]; dsimp only; rw [splitAt_of_decomp hL0_not_pre]
      have hsp_perm : ((toggleFn shapes (.iso (L0 - 1))).splits ++ (toggleFn shapes (.bb u0 v0 (pre ++ [L0] ++ suf))).splits).Perm
          ((BlockShape.iso (L0 - 1)).splits ++ (BlockShape.bb u0 v0 (pre ++ [L0] ++ suf)).splits) := by
        rw [hfx, hfy]; simp only [BlockShape.splits, List.nil_append, List.append_assoc]
        have ha : (suf ++ v0 :: (pre ++ [L0])).Perm (L0 :: v0 :: (suf ++ pre)) := by
          have h1 : (suf ++ v0 :: (pre ++ [L0])).Perm ((suf ++ v0 :: pre) ++ [L0]) := by simp [List.append_assoc]
          exact (h1.trans (List.perm_append_singleton _ _)).trans (List.Perm.cons L0 List.perm_middle)
        have hb : (pre ++ L0 :: (suf ++ [v0])).Perm (L0 :: v0 :: (pre ++ suf)) := by
          refine List.perm_middle.trans (List.Perm.cons L0 ?_)
          have : pre ++ (suf ++ [v0]) = (pre ++ suf) ++ [v0] := by simp [List.append_assoc]
          rw [this]; exact List.perm_append_singleton _ _
        exact ha.trans ((List.Perm.cons L0 (List.Perm.cons v0 List.perm_append_comm)).trans hb.symm)
      refine htwo (toggleFn shapes) (.iso (L0 - 1)) (.bb u0 v0 (pre ++ [L0] ++ suf)) rest hperm hfix ?_ ?_ ?_ ?_ hsp_perm ?_ ?_ ?_ ?_
      · rw [hfx]; exact ⟨hL0_pp, hv0_pp, hsuf_pp⟩
      · rw [hfy]; exact ⟨hu0_pp, hL0_pp, hpre_pp⟩
      · rw [hfx, hfy]; simp only [BlockShape.toBlock, listU_isoBlock, listU_bBlock]
        simp only [List.singleton_append, List.cons_append, List.append_assoc]
        refine List.Perm.cons (L0 - 1) ?_
        have h1 : (suf ++ v0 :: (u0 - 1) :: (pre ++ [L0])).Perm ((u0 - 1) :: L0 :: v0 :: (suf ++ pre)) := by
          have ha : (suf ++ v0 :: (u0 - 1) :: (pre ++ [L0])).Perm ((u0 - 1) :: (suf ++ v0 :: (pre ++ [L0]))) := by
            have : suf ++ v0 :: (u0 - 1) :: (pre ++ [L0]) = (suf ++ [v0]) ++ (u0 - 1) :: (pre ++ [L0]) := by simp
            rw [this]; exact List.perm_middle.trans (by simp)
          refine ha.trans (List.Perm.cons (u0 - 1) ?_)
          have hb : (suf ++ v0 :: (pre ++ [L0])).Perm ((suf ++ v0 :: pre) ++ [L0]) := by simp [List.append_assoc]
          exact (hb.trans (List.perm_append_singleton _ _)).trans (List.Perm.cons L0 List.perm_middle)
        have h2 : ((u0 - 1) :: (pre ++ L0 :: (suf ++ [v0]))).Perm ((u0 - 1) :: L0 :: v0 :: (pre ++ suf)) := by
          refine List.Perm.cons (u0 - 1) (List.perm_middle.trans (List.Perm.cons L0 ?_))
          have : pre ++ (suf ++ [v0]) = (pre ++ suf) ++ [v0] := by simp [List.append_assoc]
          rw [this]; exact List.perm_append_singleton _ _
        exact h1.trans ((List.Perm.cons (u0 - 1) (List.Perm.cons L0 (List.Perm.cons v0 List.perm_append_comm))).trans h2.symm)
      · rw [hfx, hfy]; simp only [BlockShape.toBlock, listV_isoBlock, listV_bBlock]
        simp only [List.singleton_append, List.cons_append, List.append_assoc]
        have h1 : (L0 :: (suf ++ (v0 - 1) :: u0 :: (pre ++ [L0 - 1]))).Perm
            ((L0 - 1) :: L0 :: u0 :: (v0 - 1) :: (suf ++ pre)) := by
          have ha : (L0 :: (suf ++ (v0 - 1) :: u0 :: (pre ++ [L0 - 1]))).Perm
              ((L0 - 1) :: L0 :: (suf ++ (v0 - 1) :: u0 :: pre)) := by
            have : L0 :: (suf ++ (v0 - 1) :: u0 :: (pre ++ [L0 - 1])) =
                (L0 :: (suf ++ (v0 - 1) :: u0 :: pre)) ++ [L0 - 1] := by simp [List.append_assoc]
            rw [this]; exact List.perm_append_singleton _ _
          refine ha.trans (List.Perm.cons (L0 - 1) (List.Perm.cons L0 ?_))
          have hb : (suf ++ (v0 - 1) :: u0 :: pre).Perm (u0 :: (suf ++ (v0 - 1) :: pre)) := by
            have : suf ++ (v0 - 1) :: u0 :: pre = (suf ++ [v0 - 1]) ++ u0 :: pre := by simp
            rw [this]; exact List.perm_middle.trans (by simp)
          exact hb.trans (List.Perm.cons u0 List.perm_middle)
        have h2 : ((L0 - 1) :: u0 :: (pre ++ L0 :: (suf ++ [v0 - 1]))).Perm
            ((L0 - 1) :: L0 :: u0 :: (v0 - 1) :: (pre ++ suf)) := by
          refine List.Perm.cons (L0 - 1) ?_
          have ha : (u0 :: (pre ++ L0 :: (suf ++ [v0 - 1]))).Perm (L0 :: u0 :: (pre ++ (suf ++ [v0 - 1]))) := by
            have : u0 :: (pre ++ L0 :: (suf ++ [v0 - 1])) = (u0 :: pre) ++ L0 :: (suf ++ [v0 - 1]) := rfl
            rw [this]; exact List.perm_middle
          refine ha.trans (List.Perm.cons L0 (List.Perm.cons u0 ?_))
          have : pre ++ (suf ++ [v0 - 1]) = (pre ++ suf) ++ [v0 - 1] := by simp [List.append_assoc]
          rw [this]; exact List.perm_append_singleton _ _
        exact h1.trans ((List.Perm.cons (L0 - 1) (List.Perm.cons L0 (List.Perm.cons u0 (List.Perm.cons (v0 - 1)
          List.perm_append_comm)))).trans h2.symm)
      · rw [hfx]; simp only [BlockShape.toBlock]
        rw [slotParity_bBlock hp hp_odd hL0_pp hv0_pp hsuf_pp, slotParity_isoBlock_even hL0m_even]
      · rw [hfy]; simp only [BlockShape.toBlock]
        rw [slotParity_bBlock hp hp_odd hu0_pp hL0_pp hpre_pp,
            slotParity_bBlock hp hp_odd hu0_pp hv0_pp hbb_val.2.2]
      · rw [hfx, hfy]; simp [BlockShape.innerCount]; omega
      · set shapes' := shapes.map (toggleFn shapes)
        have hperm' := map_perm_of_fix_rest (toggleFn shapes) hperm hfix
        rw [hfx, hfy] at hperm'
        have hL0' : minNat (shapes'.map BlockShape.splits).flatten = L0 := by
          have hs_p : (shapes'.map BlockShape.splits).flatten.Perm (shapes.map BlockShape.splits).flatten := by
            have h1 := (hperm'.map BlockShape.splits).flatten
            have h2 := (hperm.map BlockShape.splits).flatten
            simp only [List.map_cons, List.flatten_cons, ← List.append_assoc] at h1 h2
            rw [← hfx, ← hfy] at h1
            exact h1.trans ((hsp_perm.append_right _).trans h2.symm)
          exact (minNat_perm hs_p).trans hL0_def.symm
        have hfind' : findStartBB L0 shapes' = some (v0, suf) := by
          refine findStartBB_eq_some_of_unique (hperm'.symm.subset List.mem_cons_self) ?_
          intro v' suf' hm
          have hmem := hperm'.subset hm; simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · cases h; exact ⟨rfl, rfl⟩
          · cases h; exact (hu0_ne_L0 rfl).elim
          · exact ((hrest_props _ h).2.2 (by simp [BlockShape.toBlock, listV_bBlock])).elim
        have htf' : toggleFn shapes' = fun s => match s with
            | .bb u' v' pre' =>
              if u' = L0 then .iso (L0 - 1)
              else if v' = L0 then .bb u' v0 (pre' ++ [L0] ++ suf)
              else .bb u' v' pre'
            | _ => s := by
          unfold toggleFn; dsimp only; rw [hL0', hfind']; simp [hv0_ne_L0]
        intro s hs
        have hm := hperm.subset hs; simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hm
        · rw [hfx, htf']; simp
        · rw [hfy, htf']; simp [hu0_ne_L0]
        · rw [hfix s hm, htf']
          cases s with
          | iso _ => rfl
          | one _ => rfl
          | bb u' v' Ls' =>
            dsimp only; split_ifs with ha hb
            · exact ((hrest_props _ hm).2.2 (by simp [BlockShape.toBlock, listV_bBlock, ha])).elim
            · exact ((hrest_props _ hm).2.1 (by simp [BlockShape.toBlock, listU_bBlock, hb])).elim
            · rfl

-- Helper: classify a list of isUVEven blocks into BlockShapes
private lemma classify_block_list {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (ls : List (List (Bool × ℕ)))
    (hev : ∀ B ∈ ls, isUVEven B)
    (hwU : ∀ B ∈ ls, runWeight 0 B ∣ p ^ k)
    (hwV : ∀ B ∈ ls, runWeightV 0 B ∣ p ^ k) :
    ∃ ss : List BlockShape, (∀ s ∈ ss, s.valid p) ∧ ss.map BlockShape.toBlock = ls := by
  induction ls with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons B Bs ih =>
    obtain ⟨s, hsv, hBeq⟩ := even_block_classify_oddPP hp hp_odd
      (hev B List.mem_cons_self) (hwU B List.mem_cons_self) (hwV B List.mem_cons_self)
    obtain ⟨ss, hssv, hBseq⟩ := ih
      (fun C hC => hev C (List.mem_cons_of_mem B hC))
      (fun C hC => hwU C (List.mem_cons_of_mem B hC))
      (fun C hC => hwV C (List.mem_cons_of_mem B hC))
    refine ⟨s :: ss, fun x hx => ?_, by simp [hBeq, hBseq]⟩
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hsv
    · exact hssv x hx

-- Lift toggleFn_step to (P n × P n) and prove sum over (< 2 U-odd blocks, W = p^k) is 0!

lemma oddPP_lt_two_toggle_step {n p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 1 ≤ k)
    (a b : P n) (hok : okPair a b) (hW : WVal a b = p ^ k)
    (hlt : (splitBlocks (verts a b)).countP isUOdd < 2) :
    ∃ (a' b' : P n) (s_pre s_mid s_post : List BlockShape),
      splitBlocks (verts a b) =
        s_pre.map BlockShape.toBlock ++ [[(false, 0)]] ++
        s_mid.map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++
        s_post.map BlockShape.toBlock ∧
      (∀ s ∈ s_pre ++ s_mid ++ s_post, s.valid p) ∧
      splitBlocks (verts a' b') =
        (s_pre.map (toggleFn (s_pre ++ s_mid ++ s_post))).map BlockShape.toBlock ++ [[(false, 0)]] ++
        (s_mid.map (toggleFn (s_pre ++ s_mid ++ s_post))).map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++
        (s_post.map (toggleFn (s_pre ++ s_mid ++ s_post))).map BlockShape.toBlock ∧
      okPair a' b' ∧ WVal a' b' = WVal a b ∧ SVal a' b' = -SVal a b ∧
      (splitBlocks (verts a' b')).countP isUOdd < 2 ∧
      (∀ s ∈ (s_pre ++ s_mid ++ s_post).map (toggleFn (s_pre ++ s_mid ++ s_post)), s.valid p) ∧
      (∀ s ∈ s_pre ++ s_mid ++ s_post,
        toggleFn ((s_pre ++ s_mid ++ s_post).map (toggleFn (s_pre ++ s_mid ++ s_post)))
          (toggleFn (s_pre ++ s_mid ++ s_post) s) = s) := by
  obtain ⟨pre, mid, post, hbs_eq, hpre_ev, hmid_ev, hpost_ev⟩ :=
    blocks_decomp_of_lt_two_uOdd a b hok hlt
  set bs := splitBlocks (verts a b)
  have hflat : bs.flatten = verts a b := splitBlocks_flatten _
  have hv := verts_properties a b hok
  have hblks : ∀ B ∈ bs, IsBlock B := splitBlocks_isBlock hv.1 (altList_isAlt _ (altList_verts a b))
  have hok_bs : ∀ B ∈ bs, runOk 0 B := fun B hB => runPos_imp_runOk 0 B (hblks B hB).2.2
  have hW_flat : (bs.map (runWeight 0)).prod = p ^ k := by
    rw [← runWeight_flatten hok_bs, hflat, hv.2.2.1, hW]
  have hWV_flat : (bs.map (runWeightV 0)).prod = p ^ k := by
    rw [← runWeightV_flatten hok_bs, hflat, ← runWeight_eq_runWeightV_verts a b hok, hv.2.2.1, hW]
  have hdvdU : ∀ B ∈ bs, runWeight 0 B ∣ p ^ k := fun B hB => by
    rw [← hW_flat]; exact List.dvd_prod (List.mem_map.mpr ⟨B, hB, rfl⟩)
  have hdvdV : ∀ B ∈ bs, runWeightV 0 B ∣ p ^ k := fun B hB => by
    rw [← hWV_flat]; exact List.dvd_prod (List.mem_map.mpr ⟨B, hB, rfl⟩)
  have hmiduv_ev : ∀ B ∈ mid.map List.reverse, isUVEven B := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨C, hC, rfl⟩ := hB
    exact isUVEven_reverse_iff.mpr (hmid_ev C hC)
  have hmiduv_U : ∀ B ∈ mid.map List.reverse, runWeight 0 B ∣ p ^ k := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨C, hC, rfl⟩ := hB
    have hCm : C ∈ bs := by rw [hbs_eq]; simp [hC]
    rw [runWeight_reverse (hok_bs C hCm)]; exact hdvdU C hCm
  have hmiduv_V : ∀ B ∈ mid.map List.reverse, runWeightV 0 B ∣ p ^ k := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨C, hC, rfl⟩ := hB
    have hCm : C ∈ bs := by rw [hbs_eq]; simp [hC]
    rw [runWeightV_reverse (hok_bs C hCm)]; exact hdvdV C hCm
  obtain ⟨s_pre, hs_pre_val, hs_pre_eq⟩ := classify_block_list hp hp_odd pre hpre_ev
    (fun B hB => hdvdU B (by rw [hbs_eq]; simp [hB]))
    (fun B hB => hdvdV B (by rw [hbs_eq]; simp [hB]))
  obtain ⟨s_mid, hs_mid_val, hs_mid_eq⟩ := classify_block_list hp hp_odd (mid.map List.reverse)
    hmiduv_ev hmiduv_U hmiduv_V
  obtain ⟨s_post, hs_post_val, hs_post_eq⟩ := classify_block_list hp hp_odd post hpost_ev
    (fun B hB => hdvdU B (by rw [hbs_eq]; simp [hB]))
    (fun B hB => hdvdV B (by rw [hbs_eq]; simp [hB]))
  have hmid_from_s : mid = s_mid.map (fun s => s.toBlock.reverse) := by
    have h1 := congrArg (List.map List.reverse) hs_mid_eq
    simp only [List.map_map, Function.comp_def, List.reverse_reverse, List.map_id'] at h1
    exact h1.symm
  set shapes := s_pre ++ s_mid ++ s_post
  have hval : ∀ s ∈ shapes, s.valid p := fun s hs => by
    simp only [shapes, List.mem_append] at hs
    rcases hs with (h | h) | h
    · exact hs_pre_val s h
    · exact hs_mid_val s h
    · exact hs_post_val s h
  have hshapes_blocks : shapes.map BlockShape.toBlock = pre ++ mid.map List.reverse ++ post := by
    simp [shapes, hs_pre_eq, hs_mid_eq, hs_post_eq]
  set base := [(false, 0), (true, 0)] ++ (shapes.map BlockShape.toBlock).flatten
  have hU_orig := listU_verts_perm_range a b
  have hV_orig := listV_verts_perm_range a b
  have horig_eq : verts a b = pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten := by
    rw [← hflat, hbs_eq]; simp [List.append_assoc]
  have hU_base_perm : (listU base).Perm (listU (verts a b)) := by
    rw [horig_eq, show base = [(false, 0), (true, 0)] ++ (pre ++ mid.map List.reverse ++ post).flatten by
      rw [← hshapes_blocks]]
    have h0 : listU [(false, 0), (true, 0)] = [0] := rfl
    have h0U : listU [(false, 0)] = [0] := rfl
    have h0V : listU [(true, 0)] = [] := rfl
    rw [List.flatten_append, List.flatten_append,
        listU_append, listU_append, listU_append, listU_append, listU_append, listU_append,
        listU_append, h0, h0U, h0V]
    simp only [List.nil_append, List.singleton_append, List.append_assoc]
    have hrevU : (listU (mid.map List.reverse).flatten).Perm (listU mid.flatten) := by
      rw [listU_flatten, listU_flatten]
      have h1 : (mid.map List.reverse).map listU = (mid.map listU).map List.reverse := by
        simp [List.map_map, Function.comp_def, listU_reverse]
      rw [h1]; exact map_reverse_flatten_perm (mid.map listU)
    have h1 : (0 :: (listU pre.flatten ++ (listU (mid.map List.reverse).flatten ++ listU post.flatten))).Perm
        (0 :: (listU pre.flatten ++ (listU mid.flatten ++ listU post.flatten))) :=
      List.Perm.cons 0 (List.Perm.append_left _ (hrevU.append_right _))
    exact h1.trans List.perm_middle.symm
  have hV_base_perm : (listV base).Perm (listV (verts a b)) := by
    rw [horig_eq, show base = [(false, 0), (true, 0)] ++ (pre ++ mid.map List.reverse ++ post).flatten by
      rw [← hshapes_blocks]]
    have h0 : listV [(false, 0), (true, 0)] = [0] := rfl
    have h0U : listV [(false, 0)] = [] := rfl
    have h0V : listV [(true, 0)] = [0] := rfl
    rw [List.flatten_append, List.flatten_append,
        listV_append, listV_append, listV_append, listV_append, listV_append, listV_append,
        listV_append, h0, h0U, h0V]
    simp only [List.nil_append, List.singleton_append, List.append_assoc]
    have hrevV : (listV (mid.map List.reverse).flatten).Perm (listV mid.flatten) := by
      rw [listV_flatten, listV_flatten]
      have h1 : (mid.map List.reverse).map listV = (mid.map listV).map List.reverse := by
        simp [List.map_map, Function.comp_def, listV_reverse]
      rw [h1]; exact map_reverse_flatten_perm (mid.map listV)
    have h1 : (0 :: (listV pre.flatten ++ (listV (mid.map List.reverse).flatten ++ listV post.flatten))).Perm
        (0 :: ((listV pre.flatten ++ listV mid.flatten) ++ listV post.flatten)) := by
      simpa [List.append_assoc] using List.Perm.cons 0 (List.Perm.append_left _ (hrevV.append_right _))
    simpa [List.append_assoc] using h1.trans
      (List.perm_middle (l₁ := listV pre.flatten ++ listV mid.flatten) (a := 0) (l₂ := listV post.flatten)).symm
  have hU_base := hU_base_perm.trans hU_orig
  have hV_base := hV_base_perm.trans hV_orig
  -- Show (shapes.map splits).flatten.prod = p^k, hence ≠ []!
  have hW_splits : (shapes.map BlockShape.splits).flatten.prod = p ^ k := by
    rw [List.prod_flatten, List.map_map]
    have h1 : (shapes.map (List.prod ∘ BlockShape.splits)).prod =
        ((shapes.map BlockShape.toBlock).map (runWeight 0)).prod := by
      rw [List.map_map]; congr 1
      refine List.map_congr_left fun s hs => (runWeight_of_shape hp hp_odd (hval s hs)).symm
    rw [h1, hshapes_blocks]
    rw [← hW_flat, hbs_eq]
    have hmid_w : ((mid.map List.reverse).map (runWeight 0)).prod = (mid.map (runWeight 0)).prod := by
      rw [List.map_map]; congr 1
      refine List.map_congr_left fun C hC =>
        runWeight_reverse (hok_bs C (by rw [hbs_eq]; simp [hC]))
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hmid_w]
    have h0U : runWeight 0 [(false, 0)] = 1 := by simp [runWeight]
    have h0V : runWeight 0 [(true, 0)] = 1 := by simp [runWeight]
    rw [h0U, h0V]; ring
  have hne_splits : (shapes.map BlockShape.splits).flatten ≠ [] := by
    intro hnil
    rw [hnil, List.prod_nil] at hW_splits
    have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
    have hge : 3 ≤ p ^ k := calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    omega
  -- Apply toggleFn_step!
  set f := toggleFn shapes
  set shapes' := shapes.map f
  obtain ⟨hval', hpU_sh, hpV_sh, hpS_sh, hslot_eq, hinn_flip, hinv_sh⟩ :=
    toggleFn_step hp hp_odd shapes hval hU_base hV_base hne_splits
  set s_pre' := s_pre.map f
  set s_mid' := s_mid.map f
  set s_post' := s_post.map f
  set pre' := s_pre'.map BlockShape.toBlock
  set mid_uv' := s_mid'.map BlockShape.toBlock
  set mid' := mid_uv'.map List.reverse
  set post' := s_post'.map BlockShape.toBlock
  have hsh'_eq : shapes' = s_pre' ++ s_mid' ++ s_post' := by simp [shapes', shapes, s_pre', s_mid', s_post']
  have hpre'_ev : ∀ B ∈ pre', isUVEven B := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨s, hs, rfl⟩ := hB
    exact isUVEven_of_shape hp hp_odd (hval' s (by change s ∈ shapes'; rw [hsh'_eq]; simp [hs]))
  have hmiduv'_ev : ∀ B ∈ mid_uv', isUVEven B := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨s, hs, rfl⟩ := hB
    exact isUVEven_of_shape hp hp_odd (hval' s (by change s ∈ shapes'; rw [hsh'_eq]; simp [hs]))
  have hmid'_ev : ∀ B ∈ mid', isVUEven B := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨C, hC, rfl⟩ := hB
    exact isUVEven_reverse_iff.mp (by simpa using hmiduv'_ev C hC)
  have hpost'_ev : ∀ B ∈ post', isUVEven B := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨s, hs, rfl⟩ := hB
    exact isUVEven_of_shape hp hp_odd (hval' s (by change s ∈ shapes'; rw [hsh'_eq]; simp [hs]))
  set bs' := pre' ++ [[(false, 0)]] ++ mid' ++ [[(true, 0)]] ++ post'
  have hblks' : ∀ B ∈ bs', IsBlock B := by
    intro B hB
    simp only [bs', List.mem_append, List.mem_singleton] at hB
    rcases hB with (((h | rfl) | h) | rfl) | h
    · exact (hpre'_ev B h).1
    · exact ⟨by simp, trivial, le_rfl, rfl⟩
    · exact (hmid'_ev B h).1
    · exact ⟨by simp, trivial, le_rfl, rfl⟩
    · exact (hpost'_ev B h).1
  -- Show bs'.flatten is AltList!
  have hflat_uv : ∀ (ls : List (List (Bool × ℕ))), (∀ B ∈ ls, isUVEven B) →
      IsAlt ls.flatten ∧ (∀ h : ls.flatten ≠ [], (ls.flatten.head h).1 = false ∧ (ls.flatten.getLast h).1 = true) := by
    intro ls hls; induction ls with
    | nil => exact ⟨trivial, fun h => (h rfl).elim⟩
    | cons B Bs ih =>
      have hB := hls B List.mem_cons_self
      have hih := ih fun C hC => hls C (List.mem_cons_of_mem B hC)
      have hBne := hB.1.1
      obtain ⟨_, hBhd⟩ := hB.2.2
      have hBlst : (B.getLast hBne).1 = true := by
        have hl := (isAlt_last_and_lengths B hBne hB.1.2.1).1
        have hne1 : B.length % 2 ≠ 1 := by have := hB.2.1; omega
        simpa [hne1, hBhd] using hl
      refine ⟨?_, ?_⟩
      · rw [List.flatten_cons]
        exact isAlt_append_of_adj hB.1.2.1 hih.1 fun _ h2 => by
          rw [hBlst, (hih.2 h2).1]; decide
      · intro hne
        rw [head_eq_of_eq List.flatten_cons hne (by simp [hBne]),
            getLast_eq_of_eq List.flatten_cons hne (by simp [hBne]),
            List.head_append_of_ne_nil hBne]
        refine ⟨hBhd, ?_⟩
        by_cases hBs : Bs.flatten = []
        · have hgl : (B ++ Bs.flatten).getLast (by simp [hBne]) = B.getLast hBne := by simp [hBs]
          rw [hgl]; exact hBlst
        · have hgl : (B ++ Bs.flatten).getLast (by simp [hBne]) = Bs.flatten.getLast hBs := by simp [hBs]
          rw [hgl]; exact (hih.2 hBs).2
  have hflat_vu : ∀ (ls : List (List (Bool × ℕ))), (∀ B ∈ ls, isVUEven B) →
      IsAlt ls.flatten ∧ (∀ h : ls.flatten ≠ [], (ls.flatten.head h).1 = true ∧ (ls.flatten.getLast h).1 = false) := by
    intro ls hls; induction ls with
    | nil => exact ⟨trivial, fun h => (h rfl).elim⟩
    | cons B Bs ih =>
      have hB := hls B List.mem_cons_self
      have hih := ih fun C hC => hls C (List.mem_cons_of_mem B hC)
      have hBne := hB.1.1
      obtain ⟨_, hBhd⟩ := hB.2.2
      have hBlst : (B.getLast hBne).1 = false := by
        have hl := (isAlt_last_and_lengths B hBne hB.1.2.1).1
        have hne1 : B.length % 2 ≠ 1 := by have := hB.2.1; omega
        simpa [hne1, hBhd] using hl
      refine ⟨?_, ?_⟩
      · rw [List.flatten_cons]
        exact isAlt_append_of_adj hB.1.2.1 hih.1 fun _ h2 => by
          rw [hBlst, (hih.2 h2).1]; decide
      · intro hne
        rw [head_eq_of_eq List.flatten_cons hne (by simp [hBne]),
            getLast_eq_of_eq List.flatten_cons hne (by simp [hBne]),
            List.head_append_of_ne_nil hBne]
        refine ⟨hBhd, ?_⟩
        by_cases hBs : Bs.flatten = []
        · have hgl : (B ++ Bs.flatten).getLast (by simp [hBne]) = B.getLast hBne := by simp [hBs]
          rw [hgl]; exact hBlst
        · have hgl : (B ++ Bs.flatten).getLast (by simp [hBne]) = Bs.flatten.getLast hBs := by simp [hBs]
          rw [hgl]; exact (hih.2 hBs).2
  have hfl_pre' := hflat_uv pre' hpre'_ev
  have hfl_mid' := hflat_vu mid' hmid'_ev
  have hfl_post' := hflat_uv post' hpost'_ev
  have hbs'_flat_eq : bs'.flatten = pre'.flatten ++ [(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten := by
    simp [bs', List.append_assoc]
  have halt_bs' : AltList bs'.flatten := by
    have h1 : IsAlt (pre'.flatten ++ [(false, 0)]) := isAlt_append_of_adj hfl_pre'.1 trivial fun h1 _ => by
      rw [(hfl_pre'.2 h1).2, List.head_singleton]; exact Bool.false_ne_true.symm
    have h2 : IsAlt ((pre'.flatten ++ [(false, 0)]) ++ mid'.flatten) := isAlt_append_of_adj h1 hfl_mid'.1 fun h1' h2' => by
      have hgl : (pre'.flatten ++ [(false, 0)]).getLast h1' = (false, 0) := by simp
      rw [hgl, (hfl_mid'.2 h2').1]; exact Bool.false_ne_true
    have h3 : IsAlt (((pre'.flatten ++ [(false, 0)]) ++ mid'.flatten) ++ [(true, 0)]) :=
      isAlt_append_of_adj h2 trivial fun h1' _ => by
        by_cases hm : mid'.flatten = []
        · have hgl : ((pre'.flatten ++ [(false, 0)]) ++ mid'.flatten).getLast h1' = (false, 0) := by simp [hm]
          rw [hgl, List.head_singleton]; exact Bool.false_ne_true
        · have hgl : ((pre'.flatten ++ [(false, 0)]) ++ mid'.flatten).getLast h1' = mid'.flatten.getLast hm := by simp [hm]
          rw [hgl, (hfl_mid'.2 hm).2, List.head_singleton]; exact Bool.false_ne_true
    have h4 : IsAlt bs'.flatten := by
      rw [hbs'_flat_eq]
      exact isAlt_append_of_adj h3 hfl_post'.1 fun h1' h2' => by
        have hgl : (((pre'.flatten ++ [(false, 0)]) ++ mid'.flatten) ++ [(true, 0)]).getLast h1' = (true, 0) := by simp
        rw [hgl, (hfl_post'.2 h2').1]; exact Bool.false_ne_true.symm
    refine altList_of_isAlt bs'.flatten h4 fun hne => ?_
    have hne' : pre'.flatten ++ [(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten ≠ [] := by
      rwa [← hbs'_flat_eq]
    rw [head_eq_of_eq hbs'_flat_eq hne hne', getLast_eq_of_eq hbs'_flat_eq hne hne']
    constructor
    · by_cases hp0 : pre'.flatten = []
      · have heq : pre'.flatten ++ [(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten =
            (false, 0) :: (mid'.flatten ++ [(true, 0)] ++ post'.flatten) := by simp [hp0, List.append_assoc]
        rw [head_eq_of_eq heq hne' (by simp)]; rfl
      · have heq : pre'.flatten ++ [(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten =
            pre'.flatten ++ ([(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten) := by simp [List.append_assoc]
        rw [head_eq_of_eq heq hne' (by simp [hp0]), List.head_append_of_ne_nil hp0]
        exact (hfl_pre'.2 hp0).1
    · by_cases hpo0 : post'.flatten = []
      · have hgl : (pre'.flatten ++ [(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten).getLast hne' = (true, 0) := by
          simp [hpo0]
        rw [hgl]
      · have hgl : (pre'.flatten ++ [(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten).getLast hne' =
            post'.flatten.getLast hpo0 := by simp [hpo0]
        rw [hgl]; exact (hfl_post'.2 hpo0).2
  -- Base list for bs' and permutations of listU/listV!
  set base' := [(false, 0), (true, 0)] ++ (shapes'.map BlockShape.toBlock).flatten
  have hsh'_blocks : shapes'.map BlockShape.toBlock = pre' ++ mid_uv' ++ post' := by
    simp [hsh'_eq, pre', mid_uv', post']
  have hmid'_rev : mid'.map List.reverse = mid_uv' := by
    simp [mid', List.map_map, Function.comp_def, List.reverse_reverse]
  have hU_base' : (listU base').Perm (List.range (n + 1)) := by
    have h1 : (listU base').Perm (listU base) := by
      have h0' : listU base' = 0 :: listU (shapes'.map BlockShape.toBlock).flatten := by simp [base', listU]
      have h0 : listU base = 0 :: listU (shapes.map BlockShape.toBlock).flatten := by simp [base, listU]
      rw [h0', h0]; exact List.Perm.cons 0 hpU_sh
    exact h1.trans hU_base
  have hV_base' : (listV base').Perm (List.range (n + 1)) := by
    have h1 : (listV base').Perm (listV base) := by
      have h0' : listV base' = 0 :: listV (shapes'.map BlockShape.toBlock).flatten := by simp [base', listV]
      have h0 : listV base = 0 :: listV (shapes.map BlockShape.toBlock).flatten := by simp [base, listV]
      rw [h0', h0]; exact List.Perm.cons 0 hpV_sh
    exact h1.trans hV_base
  have hU_bs'_perm : (listU bs'.flatten).Perm (listU base') := by
    rw [hbs'_flat_eq, show base' = [(false, 0), (true, 0)] ++ (pre' ++ mid_uv' ++ post').flatten by
      rw [← hsh'_blocks]]
    have h0 : listU [(false, 0), (true, 0)] = [0] := rfl
    have h0U : listU [(false, 0)] = [0] := rfl
    have h0V : listU [(true, 0)] = [] := rfl
    rw [List.flatten_append, List.flatten_append,
        listU_append, listU_append, listU_append, listU_append, listU_append, listU_append,
        listU_append, h0, h0U, h0V]
    simp only [List.nil_append, List.singleton_append, List.append_assoc]
    have hrevU : (listU mid'.flatten).Perm (listU mid_uv'.flatten) := by
      rw [listU_flatten, listU_flatten]
      have h1 : mid'.map listU = (mid_uv'.map listU).map List.reverse := by
        simp [mid', List.map_map, Function.comp_def, listU_reverse]
      rw [h1]; exact map_reverse_flatten_perm (mid_uv'.map listU)
    exact List.perm_middle.trans (List.Perm.cons 0 (List.Perm.append_left _ (hrevU.append_right _)))
  have hV_bs'_perm : (listV bs'.flatten).Perm (listV base') := by
    rw [hbs'_flat_eq, show base' = [(false, 0), (true, 0)] ++ (pre' ++ mid_uv' ++ post').flatten by
      rw [← hsh'_blocks]]
    have h0 : listV [(false, 0), (true, 0)] = [0] := rfl
    have h0U : listV [(false, 0)] = [] := rfl
    have h0V : listV [(true, 0)] = [0] := rfl
    rw [List.flatten_append, List.flatten_append,
        listV_append, listV_append, listV_append, listV_append, listV_append, listV_append,
        listV_append, h0, h0U, h0V]
    simp only [List.nil_append, List.singleton_append, List.append_assoc]
    have hrevV : (listV mid'.flatten).Perm (listV mid_uv'.flatten) := by
      rw [listV_flatten, listV_flatten]
      have h1 : mid'.map listV = (mid_uv'.map listV).map List.reverse := by
        simp [mid', List.map_map, Function.comp_def, listV_reverse]
      rw [h1]; exact map_reverse_flatten_perm (mid_uv'.map listV)
    have h1 : (listV pre'.flatten ++ (listV mid'.flatten ++ 0 :: listV post'.flatten)).Perm
        (0 :: (listV pre'.flatten ++ (listV mid'.flatten ++ listV post'.flatten))) := by
      simpa [List.append_assoc] using (List.perm_middle (l₁ := listV pre'.flatten ++ listV mid'.flatten)
        (a := 0) (l₂ := listV post'.flatten))
    exact h1.trans (List.Perm.cons 0 (List.Perm.append_left _ (hrevV.append_right _)))
  obtain ⟨a', b', hv'⟩ := exists_pair_of_altList bs'.flatten halt_bs'
    (hU_bs'_perm.trans hU_base') (hV_bs'_perm.trans hV_base')
  have hok_bs' : ∀ B ∈ bs', runOk 0 B := fun B hB => runPos_imp_runOk 0 B (hblks' B hB).2.2
  have hok' : okPair a' b' := okPair_of_runOk_verts a' b' (hv'.symm ▸ runOk_flatten hok_bs')
  have hv'_props := verts_properties a' b' hok'
  -- WVal preserved!
  have hW_eq : WVal a' b' = WVal a b := by
    rw [← hv'_props.2.2.1, hv', runWeight_flatten hok_bs', hW]
    have hmid'_w : (mid'.map (runWeight 0)).prod = (mid_uv'.map (runWeight 0)).prod := by
      simp only [mid', List.map_map]; congr 1
      refine List.map_congr_left fun C hC =>
        runWeight_reverse (runPos_imp_runOk 0 C (hmiduv'_ev C hC).1.2.2)
    have h0U : runWeight 0 [(false, 0)] = 1 := by simp [runWeight]
    have h0V : runWeight 0 [(true, 0)] = 1 := by simp [runWeight]
    have hprod' : (bs'.map (runWeight 0)).prod = ((shapes'.map BlockShape.toBlock).map (runWeight 0)).prod := by
      rw [hsh'_blocks]
      simp only [bs', List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        hmid'_w, h0U, h0V]
      ring
    rw [hprod']
    have hprod_sp : ((shapes'.map BlockShape.toBlock).map (runWeight 0)).prod =
        (shapes'.map BlockShape.splits).flatten.prod := by
      have haux : ∀ (ls : List BlockShape), (∀ s ∈ ls, s.valid p) →
          ((ls.map BlockShape.toBlock).map (runWeight 0)).prod = (ls.map BlockShape.splits).flatten.prod := by
        intro ls hls; induction ls with
        | nil => simp
        | cons s ss ih =>
          simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.prod_append,
            runWeight_of_shape hp hp_odd (hls s List.mem_cons_self),
            ih fun t ht => hls t (List.mem_cons_of_mem s ht)]
      exact haux shapes' hval'
    rw [hprod_sp, hpS_sh.prod_eq, hW_splits]
  -- SVal flips sign!
  have hS_neg : SVal a' b' = -SVal a b := by
    rw [SVal_eq_neg_one_pow a' b' hok', SVal_eq_neg_one_pow a b hok]
    have hndU_orig : (listU (pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten)).Nodup := by
      rw [← horig_eq]; exact hU_orig.nodup_iff.mpr List.nodup_range
    have hndV_orig : (listV (pre.flatten ++ [(false, 0)] ++ mid.flatten ++ [(true, 0)] ++ post.flatten)).Nodup := by
      rw [← horig_eq]; exact hV_orig.nodup_iff.mpr List.nodup_range
    have hndU_new : (listU (pre'.flatten ++ [(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten)).Nodup := by
      rw [← hbs'_flat_eq, ← hv']; exact (listU_verts_perm_range a' b').nodup_iff.mpr List.nodup_range
    have hndV_new : (listV (pre'.flatten ++ [(false, 0)] ++ mid'.flatten ++ [(true, 0)] ++ post'.flatten)).Nodup := by
      rw [← hbs'_flat_eq, ← hv']; exact (listV_verts_perm_range a' b').nodup_iff.mpr List.nodup_range
    have hmv1 := move_zeros_to_front hpre_ev hmid_ev hpost_ev hndU_orig hndV_orig
    have hmv2 := move_zeros_to_front hpre'_ev hmid'_ev hpost'_ev hndU_new hndV_new
    dsimp only at hmv1 hmv2
    rw [← horig_eq, ← hshapes_blocks] at hmv1
    rw [← hbs'_flat_eq, ← hv', hmid'_rev, ← hsh'_blocks] at hmv2
    rw [neg_one_pow_eq_of_mod_two hmv2, neg_one_pow_eq_of_mod_two hmv1]
    have hbs1 := even_blocks_baseSign hp hp_odd shapes hval base rfl hU_base hV_base
    have hbs2 := even_blocks_baseSign hp hp_odd shapes' hval' base' rfl hU_base' hV_base'
    -- Compare mid_uv' slot-parity sums mod 2!
    have hmid_par : ((mid_uv'.map fun B => (listU B).length + (listU B).sum).sum) % 2 =
        (((mid.map List.reverse).map fun B => (listU B).length + (listU B).sum).sum) % 2 := by
      rw [← hs_mid_eq]
      simp only [mid_uv', s_mid', List.map_map, Function.comp_def]
      have hsum_mod : ∀ (ls : List BlockShape), (∀ s ∈ ls, s ∈ shapes) →
          (ls.map fun s => (listU (f s).toBlock).length + (listU (f s).toBlock).sum).sum % 2 =
          (ls.map fun s => (listU s.toBlock).length + (listU s.toBlock).sum).sum % 2 := by
        intro ls hls; induction ls with
        | nil => rfl
        | cons x xs ih =>
          have hx : ((listU (f x).toBlock).length + (listU (f x).toBlock).sum) % 2 =
              ((listU x.toBlock).length + (listU x.toBlock).sum) % 2 :=
            hslot_eq x (hls x List.mem_cons_self)
          have hih := ih fun y hy => hls y (List.mem_cons_of_mem x hy)
          simp only [List.map_cons, List.sum_cons]; omega
      exact hsum_mod s_mid fun s hs => by simp [shapes, hs]
    dsimp only [base, base'] at hbs1 hbs2
    rw [pow_add, hbs2, pow_add, hbs1, neg_one_pow_eq_of_mod_two hmid_par]
    rw [neg_one_pow_eq_neg_of_mod_two hinn_flip]
    ring
  -- countP isUOdd < 2 for bs'
  have hlt' : (splitBlocks (verts a' b')).countP isUOdd < 2 := by
    rw [hv', splitBlocks_flatten_of_blocks hblks']
    have h0_ev : ∀ ls : List (List (Bool × ℕ)), (∀ B ∈ ls, B.length % 2 = 0) → ls.countP isUOdd = 0 := by
      intro ls hls; refine List.countP_eq_zero.mpr fun B hB => ?_
      have hev := hls B hB
      unfold isUOdd; simp [show B.length % 2 ≠ 1 by omega]
    have h1 : pre'.countP isUOdd = 0 := h0_ev pre' fun B hB => (hpre'_ev B hB).2.1
    have h2 : mid'.countP isUOdd = 0 := h0_ev mid' fun B hB => (hmid'_ev B hB).2.1
    have h3 : post'.countP isUOdd = 0 := h0_ev post' fun B hB => (hpost'_ev B hB).2.1
    have hU0 : isUOdd [(false, 0)] = true := by decide
    have hV0 : isUOdd [(true, 0)] = false := by decide
    simp only [bs', List.countP_append, List.countP_singleton, h1, h2, h3, hU0, hV0,
      Bool.false_eq_true, ↓reduceIte]
    omega
  refine ⟨a', b', s_pre, s_mid, s_post, ?_, hval, ?_, hok', hW_eq, hS_neg, hlt', hval', hinv_sh⟩
  · rw [hbs_eq, hs_pre_eq, hmid_from_s, hs_post_eq]
  · rw [hv', splitBlocks_flatten_of_blocks hblks']
    simp [bs', pre', mid', mid_uv', post', s_pre', s_mid', s_post', f, shapes, List.map_map, Function.comp_def]

-- Main cancellation theorem: sum over all okPair with Odd WVal ∧ IsPrimePow WVal is 0!

lemma sum_odd_primePow_eq_zero {n : ℕ} :
    ∑ p : P n × P n with okPair p.1 p.2 ∧ Odd (WVal p.1 p.2) ∧ IsPrimePow (WVal p.1 p.2),
      SVal p.1 p.2 * (WVal p.1 p.2 : ℤ) = 0 := by
  let S := (univ : Finset (P n × P n)).filter fun p =>
    okPair p.1 p.2 ∧ Odd (WVal p.1 p.2) ∧ IsPrimePow (WVal p.1 p.2)
  let S_ge := S.filter fun p => 2 ≤ (splitBlocks (verts p.1 p.2)).countP isUOdd
  let S_lt := S.filter fun p => (splitBlocks (verts p.1 p.2)).countP isUOdd < 2
  have hsplit : S = S_ge ∪ S_lt := by
    ext p; simp only [S_ge, S_lt, mem_union, mem_filter]; constructor
    · intro hp; by_cases h : 2 ≤ (splitBlocks (verts p.1 p.2)).countP isUOdd
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint S_ge S_lt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  change ∑ p ∈ S, SVal p.1 p.2 * (WVal p.1 p.2 : ℤ) = 0
  rw [hsplit, sum_union hdisj]
  have hge0 : ∑ p ∈ S_ge, SVal p.1 p.2 * (WVal p.1 p.2 : ℤ) = 0 := by
    have heq : S_ge = (univ : Finset (P n × P n)).filter fun p =>
        okPair p.1 p.2 ∧ (Odd (WVal p.1 p.2) ∧ IsPrimePow (WVal p.1 p.2)) ∧
          2 ≤ (splitBlocks (verts p.1 p.2)).countP isUOdd := by
      ext p; simp [S_ge, S, and_assoc]
    rw [heq]
    simpa only [and_assoc] using sum_ge_two_uOdd_eq_zero (n := n) (fun w => Odd w ∧ IsPrimePow w)
  rw [hge0, zero_add]
  -- Now prove ∑ p ∈ S_lt, ... = 0 via Finset.sum_involution!
  -- First note that for any p ∈ S_lt, WVal = p0^k0 with p0 odd prime, k0 ≥ 1!
  have hprime_of_mem : ∀ x ∈ S_lt, ∃ p0 k0 : ℕ, p0.Prime ∧ Odd p0 ∧ 1 ≤ k0 ∧ WVal x.1 x.2 = p0 ^ k0 := by
    intro x hx
    have ⟨_, hodd, hpp⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p0, k0, hp0, hk0, hW⟩ := hpp
    have hp0_odd : Odd p0 := by
      by_contra hev
      have hp0_2 : p0 = 2 := by
        have h2 : Even p0 := Nat.not_odd_iff_even.mp hev
        obtain ⟨m, hm⟩ := h2
        have h2d : 2 ∣ p0 := ⟨m, by omega⟩
        rcases hp0.eq_one_or_self_of_dvd 2 h2d with h | h
        · omega
        · exact h.symm
      rw [hp0_2] at hW
      have hevW : Even (WVal x.1 x.2) := by
        rw [← hW]; exact (even_two).pow_of_ne_zero (by omega)
      exact (Nat.not_even_iff_odd.mpr hodd) hevW
    exact ⟨p0, k0, hp0, hp0_odd, hk0, hW.symm⟩
  -- Canonical deterministic next element via oddPP_lt_two_toggle_step!
  have hstep : ∀ x ∈ S_lt, ∃ y ∈ S_lt,
      WVal y.1 y.2 = WVal x.1 x.2 ∧ SVal y.1 y.2 = -SVal x.1 x.2 ∧
      ∀ (p0 k0 : ℕ) (hp0 : p0.Prime) (hp0_odd : Odd p0), WVal x.1 x.2 = p0 ^ k0 →
      ∀ s_pre s_mid s_post : List BlockShape,
        splitBlocks (verts x.1 x.2) =
          s_pre.map BlockShape.toBlock ++ [[(false, 0)]] ++
          s_mid.map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++
          s_post.map BlockShape.toBlock →
        (∀ s ∈ s_pre ++ s_mid ++ s_post, s.valid p0) →
        splitBlocks (verts y.1 y.2) =
          (s_pre.map (toggleFn (s_pre ++ s_mid ++ s_post))).map BlockShape.toBlock ++ [[(false, 0)]] ++
          (s_mid.map (toggleFn (s_pre ++ s_mid ++ s_post))).map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++
          (s_post.map (toggleFn (s_pre ++ s_mid ++ s_post))).map BlockShape.toBlock := by
    intro x hx
    obtain ⟨p0, k0, hp0, hp0_odd, hk0, hW0⟩ := hprime_of_mem x hx
    have ⟨hok, hodd, hpp⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
    have hlt := (mem_filter.mp hx).2
    obtain ⟨a', b', sp, sm, spo, hdec, hval0, hdec', hok', hW', hS', hlt', _, _⟩ :=
      oddPP_lt_two_toggle_step hp0 hp0_odd hk0 x.1 x.2 hok hW0 hlt
    refine ⟨(a', b'), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hok', hW'.symm ▸ hodd, hW'.symm ▸ hpp⟩, hlt'⟩,
      hW', hS', ?_⟩
    intro p1 k1 hp1 hp1_odd hW1 s_pre s_mid s_post hdec1 hval1
    -- p1 = p0 since p1^k1 = p0^k0 with both prime and k0 ≥ 1!
    have hp_eq : p1 = p0 := by
      have hd : p0 ∣ p1 ^ k1 := by rw [← hW1, hW0]; exact dvd_pow_self p0 (by omega)
      have hd1 : p0 ∣ p1 := hp0.dvd_of_dvd_pow hd
      rcases (Nat.dvd_prime hp1).mp hd1 with h1 | h1
      · exact (hp0.ne_one h1).elim
      · exact h1.symm
    subst p1
    -- Uniqueness of (pre, mid, post) from splitFirst isUOdd and splitFirst isVOdd!
    have huniq_decomp : s_pre.map BlockShape.toBlock = sp.map BlockShape.toBlock ∧
        s_mid.map (fun s => s.toBlock.reverse) = sm.map (fun s => s.toBlock.reverse) ∧
        s_post.map BlockShape.toBlock = spo.map BlockShape.toBlock := by
      have hcat := hdec1.symm.trans hdec
      have hnoU_ev : ∀ ls : List BlockShape, (∀ s ∈ ls, s.valid p0) →
          ∀ B ∈ ls.map BlockShape.toBlock, isUOdd B = false := by
        intro ls hls B hB; rw [List.mem_map] at hB; obtain ⟨s, hs, rfl⟩ := hB
        have hev := (isUVEven_of_shape hp0 hp0_odd (hls s hs)).2.1
        unfold isUOdd; simp [show s.toBlock.length % 2 ≠ 1 by omega]
      have hnoV_rev : ∀ ls : List BlockShape, (∀ s ∈ ls, s.valid p0) →
          ∀ B ∈ ls.map (fun s => s.toBlock.reverse), isVOdd B = false := by
        intro ls hls B hB; rw [List.mem_map] at hB; obtain ⟨s, hs, rfl⟩ := hB
        have hev := (isUVEven_of_shape hp0 hp0_odd (hls s hs)).2.1
        unfold isVOdd; simp [show s.toBlock.length % 2 ≠ 1 by omega]
      have hs1 := congrArg (splitFirst isUOdd) hcat
      have hsf1 : splitFirst isUOdd (s_pre.map BlockShape.toBlock ++ [[(false, 0)]] ++
            (s_mid.map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++ s_post.map BlockShape.toBlock)) =
          some (s_pre.map BlockShape.toBlock, [(false, 0)],
            s_mid.map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++ s_post.map BlockShape.toBlock) :=
        splitFirst_of_decomp isUOdd (hnoU_ev s_pre fun s hs => hval1 s (by simp [hs])) (by decide)
      have hsf2 : splitFirst isUOdd (sp.map BlockShape.toBlock ++ [[(false, 0)]] ++
            (sm.map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++ spo.map BlockShape.toBlock)) =
          some (sp.map BlockShape.toBlock, [(false, 0)],
            sm.map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++ spo.map BlockShape.toBlock) :=
        splitFirst_of_decomp isUOdd (hnoU_ev sp fun s hs => hval0 s (by simp [hs])) (by decide)
      simp only [List.append_assoc] at hs1 hsf1 hsf2
      rw [hsf1, hsf2] at hs1
      simp only [Option.some.injEq, Prod.mk.injEq] at hs1
      obtain ⟨hpre_eq, _, hrest_eq⟩ := hs1
      have hs2 := congrArg (splitFirst isVOdd) hrest_eq
      have hsf3 : splitFirst isVOdd (s_mid.map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++
            s_post.map BlockShape.toBlock) =
          some (s_mid.map (fun s => s.toBlock.reverse), [(true, 0)], s_post.map BlockShape.toBlock) :=
        splitFirst_of_decomp isVOdd (hnoV_rev s_mid fun s hs => hval1 s (by simp [hs])) (by decide)
      have hsf4 : splitFirst isVOdd (sm.map (fun s => s.toBlock.reverse) ++ [[(true, 0)]] ++
            spo.map BlockShape.toBlock) =
          some (sm.map (fun s => s.toBlock.reverse), [(true, 0)], spo.map BlockShape.toBlock) :=
        splitFirst_of_decomp isVOdd (hnoV_rev sm fun s hs => hval0 s (by simp [hs])) (by decide)
      simp only [List.append_assoc] at hs2 hsf3 hsf4
      rw [hsf3, hsf4] at hs2
      simp only [Option.some.injEq, Prod.mk.injEq] at hs2
      exact ⟨hpre_eq, hs2.1, hs2.2.2⟩
    -- By toBlock injectivity, s_pre = sp, s_mid = sm, s_post = spo!
    have hinj_list : ∀ (l₁ l₂ : List BlockShape),
        (∀ s ∈ l₁, s.valid p0) → (∀ s ∈ l₂, s.valid p0) →
        l₁.map BlockShape.toBlock = l₂.map BlockShape.toBlock → l₁ = l₂ := by
      intro l₁ l₂; induction l₁ generalizing l₂ with
      | nil => intro _ _ h; cases l₂ with | nil => rfl | cons _ _ => simp at h
      | cons a as ih =>
        intro h1 h2 h; cases l₂ with
        | nil => simp at h
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hab := BlockShape.toBlock_inj hp0 hp0_odd (h1 a List.mem_cons_self)
            (h2 b List.mem_cons_self) h.1
          rw [hab, ih bs (fun s hs => h1 s (List.mem_cons_of_mem a hs))
            (fun s hs => h2 s (List.mem_cons_of_mem b hs)) h.2]
    have hsp_eq : s_pre = sp := hinj_list s_pre sp (fun s hs => hval1 s (by simp [hs]))
      (fun s hs => hval0 s (by simp [hs])) huniq_decomp.1
    have hsm_eq : s_mid = sm := by
      have h1 := congrArg (List.map List.reverse) huniq_decomp.2.1
      simp only [List.map_map, Function.comp_def, List.reverse_reverse] at h1
      exact hinj_list s_mid sm (fun s hs => hval1 s (by simp [hs]))
        (fun s hs => hval0 s (by simp [hs])) h1
    have hspo_eq : s_post = spo := hinj_list s_post spo (fun s hs => hval1 s (by simp [hs]))
      (fun s hs => hval0 s (by simp [hs])) huniq_decomp.2.2
    rw [hsp_eq, hsm_eq, hspo_eq]
    exact hdec'
  let g : ∀ x ∈ S_lt, P n × P n := fun x hx => Classical.choose (hstep x hx)
  refine Finset.sum_involution g ?_ ?_ ?_ ?_
  · intro x hx
    have hg := Classical.choose_spec (hstep x hx)
    rw [hg.2.1, hg.2.2.1]; ring
  · intro x hx _
    have hg := Classical.choose_spec (hstep x hx)
    intro heq
    have h1 : (g x hx).1 = x.1 := congrArg Prod.fst heq
    have h2 : (g x hx).2 = x.2 := congrArg Prod.snd heq
    have hs : SVal (g x hx).1 (g x hx).2 = -SVal x.1 x.2 := hg.2.2.1
    rw [h1, h2] at hs
    have hnz := SVal_ne_zero x.1 x.2
    omega
  · intro x hx
    exact (Classical.choose_spec (hstep x hx)).1
  · intro x hx
    have hg1 := Classical.choose_spec (hstep x hx)
    have hg2 := Classical.choose_spec (hstep (g x hx) hg1.1)
    obtain ⟨p0, k0, hp0, hp0_odd, hk0, hW0⟩ := hprime_of_mem x hx
    have hok := (mem_filter.mp (mem_filter.mp hx).1).2.1
    have hlt := (mem_filter.mp hx).2
    obtain ⟨a', b', sp, sm, spo, hdec, hval0, hdec', _, _, _, _, hval1_raw, hinv0⟩ :=
      oddPP_lt_two_toggle_step hp0 hp0_odd hk0 x.1 x.2 hok hW0 hlt
    have hgy_dec := hg1.2.2.2 p0 k0 hp0 hp0_odd hW0 sp sm spo hdec hval0
    set f := toggleFn (sp ++ sm ++ spo)
    have hval1 : ∀ s ∈ sp.map f ++ sm.map f ++ spo.map f, s.valid p0 := by
      intro s hs; apply hval1_raw
      simpa [f] using hs
    have hgg_dec := hg2.2.2.2 p0 k0 hp0 hp0_odd (hg1.2.1.trans hW0)
      (sp.map f) (sm.map f) (spo.map f) hgy_dec hval1
    have hmap_back : ∀ ls : List BlockShape, (∀ s ∈ ls, s ∈ sp ++ sm ++ spo) →
        (ls.map f).map (toggleFn (sp.map f ++ sm.map f ++ spo.map f)) = ls := by
      intro ls hls
      rw [List.map_map]
      refine list_map_eq_self fun s hs => ?_
      have heq_f : sp.map f ++ sm.map f ++ spo.map f = (sp ++ sm ++ spo).map f := by simp
      rw [heq_f]
      exact hinv0 s (hls s hs)
    rw [hmap_back sp (fun s hs => by simp [hs]),
        hmap_back sm (fun s hs => by simp [hs]),
        hmap_back spo (fun s hs => by simp [hs]), ← hdec] at hgg_dec
    change splitBlocks (verts (g (g x hx) hg1.1).1 (g (g x hx) hg1.1).2) = splitBlocks (verts x.1 x.2) at hgg_dec
    have hv_eq : verts (g (g x hx) hg1.1).1 (g (g x hx) hg1.1).2 = verts x.1 x.2 := by
      have hfl := congrArg List.flatten hgg_dec
      rwa [splitBlocks_flatten, splitBlocks_flatten] at hfl
    obtain ⟨h1, h2⟩ := verts_inj hv_eq
    exact Prod.ext h1 h2


end Mo385398OddPP

theorem OMA.solution : OMA.R_mo_385398_R2_H2_R1.H1 := by
  classical
  intro n
  dsimp only
  have hfull := Mo385398CutExpand.full_cut_identity n
  dsimp only at hfull
  rw [hfull]
  congr 1
  have hsplit :
      (∑ a : Equiv.Perm (Fin (n + 1)), ∑ b : Equiv.Perm (Fin (n + 1)),
        if (∀ i, (∑ j ∈ Finset.Ici i, (b j).val) ≤ (∑ j ∈ Finset.Ici i, (a j).val) ∧
            ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val) ≤ (a i).val ∧
            (a i).val ≤ (b i).val + ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val))
        then (a.sign : ℤ) * (b.sign : ℤ) *
            (-1 : ℤ) ^ (∑ i, ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)) *
            ((∏ i, (a i).val.choose ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val) : ℕ) : ℤ)
        else 0) =
      (∑ a : Equiv.Perm (Fin (n + 1)), ∑ b : Equiv.Perm (Fin (n + 1)),
        if (∀ i, (∑ j ∈ Finset.Ici i, (b j).val) ≤ (∑ j ∈ Finset.Ici i, (a j).val) ∧
            ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val) ≤ (a i).val ∧
            (a i).val ≤ (b i).val + ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)) ∧
            (Even (∏ i, (a i).val.choose ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)) ∨
             ¬ IsPrimePow (∏ i, (a i).val.choose ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)))
        then (a.sign : ℤ) * (b.sign : ℤ) *
            (-1 : ℤ) ^ (∑ i, ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)) *
            ((∏ i, (a i).val.choose ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val) : ℕ) : ℤ)
        else 0) +
      (∑ a : Equiv.Perm (Fin (n + 1)), ∑ b : Equiv.Perm (Fin (n + 1)),
        if Mo385398OddPP.okPair a b ∧ Odd (Mo385398OddPP.WVal a b) ∧ IsPrimePow (Mo385398OddPP.WVal a b)
        then Mo385398OddPP.SVal a b * (Mo385398OddPP.WVal a b : ℤ)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hok : Mo385398OddPP.okPair a b
    · have hok' : ∀ i, (∑ j ∈ Finset.Ici i, (b j).val) ≤ (∑ j ∈ Finset.Ici i, (a j).val) ∧
          ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val) ≤ (a i).val ∧
          (a i).val ≤ (b i).val + ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val) := hok
      by_cases hev : Even (Mo385398OddPP.WVal a b)
      · have hno : ¬ Odd (Mo385398OddPP.WVal a b) := Nat.not_odd_iff_even.mpr hev
        have hev' : Even (∏ i, (a i).val.choose ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)) := hev
        rw [if_pos hok', if_pos ⟨hok', Or.inl hev'⟩, if_neg (by tauto), add_zero]
      · have hodd : Odd (Mo385398OddPP.WVal a b) := Nat.not_even_iff_odd.mp hev
        have hev' : ¬ Even (∏ i, (a i).val.choose ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)) := hev
        by_cases hpp : IsPrimePow (Mo385398OddPP.WVal a b)
        · have hpp' : IsPrimePow (∏ i, (a i).val.choose ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)) := hpp
          rw [if_pos hok', if_neg (by tauto), if_pos ⟨hok, hodd, hpp⟩, zero_add]
          rfl
        · have hpp' : ¬ IsPrimePow (∏ i, (a i).val.choose ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val)) := hpp
          rw [if_pos hok', if_pos ⟨hok', Or.inr hpp'⟩, if_neg (by tauto), add_zero]
    · have hok' : ¬ ∀ i, (∑ j ∈ Finset.Ici i, (b j).val) ≤ (∑ j ∈ Finset.Ici i, (a j).val) ∧
          ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val) ≤ (a i).val ∧
          (a i).val ≤ (b i).val + ((∑ j ∈ Finset.Ici i, (a j).val) - ∑ j ∈ Finset.Ici i, (b j).val) := hok
      rw [if_neg hok', if_neg (by tauto), if_neg (by tauto), add_zero]
  have hzero :
      (∑ a : Equiv.Perm (Fin (n + 1)), ∑ b : Equiv.Perm (Fin (n + 1)),
        if Mo385398OddPP.okPair a b ∧ Odd (Mo385398OddPP.WVal a b) ∧ IsPrimePow (Mo385398OddPP.WVal a b)
        then Mo385398OddPP.SVal a b * (Mo385398OddPP.WVal a b : ℤ)
        else 0) = 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Mo385398OddPP.sum_odd_primePow_eq_zero (n := n)
  rw [hsplit, hzero, add_zero]
