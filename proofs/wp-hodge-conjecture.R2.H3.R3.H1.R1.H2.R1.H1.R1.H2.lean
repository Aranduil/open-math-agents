import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge
/-!
# The ambient Segre image of X times the projective line

Use ambient partial traces for both projections. The equations are
the two-by-two minors and the defining equations of X applied to
each column. A nonzero pivot in a matrix satisfying these equations
exhibits the inverse factorization up to a common scalar. The second
projection works on every pure tensor, even outside the specified X.

The coordinate identities and minors are adapted from Route04.Bi
by @William7743. The scalar and projector lemmas of @tharunekam,
@AnilAlapati and @matthewalbert-tech are used through the ancestors.
Source https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R3.H2.lean
Original statement by @Hennyrick.
-/

noncomputable section
namespace MomentSegre
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open OMA.R_wp_hodge_conjecture_R2_H3_R3 (eval_smul equations_at)
open scoped Classical BigOperators
variable {n m N : ℕ}
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
def norm2 (z : Vec n) : ℂ := ∑ i, z i * star (z i)

abbrev Index (n m N : ℕ) := Fin (N+1) ≃ Fin (n+1) × Fin (m+1)
def column (e : Index n m N) (b : Fin (m+1)) (i : Fin (n+1)) := e.symm (i,b)
def row (e : Index n m N) (a : Fin (n+1)) (j : Fin (m+1)) := e.symm (a,j)

def pureRow (e : Index n m N) (u : Vec n) (v : Vec m) : Vec N :=
  fun a => u (e a).1 * v (e a).2

def tensor (e : Index n m N) (x : HSpace n) (y : HSpace m) : HSpace N :=
  fun a => x ((e a.1).1,(e a.2).1) * y ((e a.1).2,(e a.2).2)

def base (e : Index n m N) (z : HSpace N) : HSpace n :=
  fun a => ∑ j, z (column e j a.1,column e j a.2)

def fibre (e : Index n m N) (z : HSpace N) : HSpace m :=
  fun b => ∑ i, z (row e i b.1,row e i b.2)

lemma pure_ne (e : Index n m N) {u : Vec n} {v : Vec m} (nu : u ≠ 0) (nv : v ≠ 0) :
    pureRow e u v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nv
  intro eq
  have h := congrFun eq (e.symm (i,j))
  simp only [pureRow,Equiv.apply_symm_apply,Pi.zero_apply] at h
  exact (mul_ne_zero hi hj) h

lemma pure_norm (e : Index n m N) (u : Vec n) (v : Vec m) :
    norm2 (pureRow e u v) = norm2 u * norm2 v := by
  unfold norm2
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun i j => u i * star (u i) * (v j * star (v j)))]
  apply Fintype.sum_equiv e
  intro a
  simp only [pureRow,star_mul']
  ring

lemma proj_tensor (e : Index n m N) (u : Vec n) (v : Vec m) :
    projPt (pureRow e u v) = tensor e (projPt u) (projPt v) := by
  funext a
  change pureRow e u v a.1 * star (pureRow e u v a.2) / norm2 (pureRow e u v) = _
  rw [pure_norm]
  simp only [tensor,projPt,pureRow,star_mul',norm2,div_mul_div_comm]
  ring

lemma trace {v : Vec n} (h : v ≠ 0) : ∑ i, projPt v (i,i) = 1 := by
  unfold projPt
  rw [← Finset.sum_div,div_self (normSum_ne_zero' h)]

lemma base_tensor (e : Index n m N) (x : HSpace n) {y : HSpace m}
    (h : ∑ j, y (j,j) = 1) : base e (tensor e x y) = x := by
  funext a
  simp only [base,column,tensor,Equiv.apply_symm_apply,← Finset.mul_sum,h,mul_one]

lemma fibre_tensor (e : Index n m N) {x : HSpace n} (y : HSpace m)
    (h : ∑ j, x (j,j) = 1) : fibre e (tensor e x y) = y := by
  funext a
  simp only [fibre,row,tensor,Equiv.apply_symm_apply,← Finset.sum_mul,h,one_mul]


open MvPolynomial
def minor (e : Index n m N) (a b : Fin (N+1)) : MvPolynomial (Fin (N+1)) ℂ :=
  X a * X b - X (column e (e b).2 (e a).1) * X (row e (e b).1 (e a).2)

lemma minor_zero (e : Index n m N) (a b : Fin (N+1)) (u : Vec n) (v : Vec m) :
    eval (pureRow e u v) (minor e a b) = 0 := by
  simp only [minor,map_sub,map_mul,eval_X,pureRow,column,row,Equiv.apply_symm_apply]
  ring

lemma homogeneous_minor (e : Index n m N) (a b : Fin (N+1)) :
    (minor e a b).IsHomogeneous 2 :=
  ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))

lemma pull_column (e : Index n m N) (u : Vec n) (v : Vec m) (b : Fin (m+1))
    {f : MvPolynomial (Fin (n+1)) ℂ} {d : ℕ} (hom : f.IsHomogeneous d)
    (zero : eval u f = 0) : eval (pureRow e u v) (rename (column e b) f) = 0 := by
  have eq : pureRow e u v ∘ column e b = v b • u := by
    funext i; simp [pureRow,column,mul_comm]
  rw [eval_rename,eq,eval_smul hom,zero,mul_zero]

def image (e : Index n 1 N) (X : Set (HSpace n)) : Set (HSpace N) :=
  {y | ∃ u : Vec n, ∃ v : Vec 1, u ≠ 0 ∧ v ≠ 0 ∧ projPt (pureRow e u v) = y ∧ projPt u ∈ X}

theorem algebraic (e : Index n 1 N) {X : Set (HSpace n)} (alg : ProjAlg n X) :
    ProjAlg N (image e X) := by
  obtain ⟨S,hs,desc⟩ := alg
  refine ⟨{p | (∃ a b, p = minor e a b) ∨ (∃ b, ∃ f ∈ S, p = rename (column e b) f)},?_,?_⟩
  · rintro p (⟨a,b,rfl⟩|⟨b,f,hf,rfl⟩)
    · exact ⟨2,homogeneous_minor _ _ _⟩
    obtain ⟨d,hd⟩ := hs f hf
    exact ⟨d,hd.rename_isHomogeneous⟩
  intro y
  constructor
  · rintro ⟨u,v,nu,nv,rfl,hu⟩
    refine ⟨_,pure_ne e nu nv,rfl,?_⟩
    rintro p (⟨a,b,rfl⟩|⟨b,f,hf,rfl⟩)
    · exact minor_zero _ _ _ _ _
    obtain ⟨d,hd⟩ := hs f hf
    exact pull_column _ _ _ _ hd ((equations_at hs desc u nu).mp hu f hf)
  rintro ⟨w,nw,rfl,zero⟩
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nw
  have nb : w b ≠ 0 := hb
  let u := w ∘ column e (e b).2
  let v := w ∘ row e (e b).1
  have nu : u ≠ 0 := by
    intro h
    exact nb (by simpa [u,column] using congrFun h (e b).1)
  have nv : v ≠ 0 := by
    intro h
    exact nb (by simpa [v,row] using congrFun h (e b).2)
  have fact : pureRow e u v = w b • w := by
    funext a
    have h := zero _ (Or.inl ⟨a,b,rfl⟩)
    simp only [minor,map_sub,map_mul,eval_X,sub_eq_zero] at h
    rw [Pi.smul_apply,smul_eq_mul,mul_comm (w b)]
    exact h.symm
  refine ⟨u,v,nu,nv,?_,(desc _).mpr ⟨u,nu,rfl,?_⟩⟩
  · rw [fact,projPt_smul _ nb]
  intro f hf
  have h := zero _ (Or.inr ⟨(e b).2,f,hf,rfl⟩)
  rwa [eval_rename] at h

end MomentSegre

open OMA.S_wp_hodge_conjecture MomentSegre

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro n X hx
  let N := 2*n+1
  let e : Index n 1 N := Fintype.equivOfCardEq (by
    simp [N]
    <;> omega)
  let F : C(HSpace N,HSpace n) := ⟨base e,by unfold base; fun_prop⟩
  let P : C(HSpace N,HSpace 1) := ⟨fibre e,by unfold fibre; fun_prop⟩
  refine ⟨N,e.symm,image e X,F,P,algebraic e hx,?_,?_,?_⟩
  · rintro _ ⟨z,w,nz,nw,rfl,inside⟩
    refine ⟨z,w,nz,nw,rfl,inside,?_,?_⟩
    · rw [proj_tensor]
      exact base_tensor _ _ (trace nw)
    rw [proj_tensor]
    exact fibre_tensor _ _ (trace nz)
  · intro z w nz _
    change fibre e (projPt (pureRow e z w)) = projPt w
    rw [proj_tensor]
    exact fibre_tensor _ _ (trace nz)
  · exact fun z w nz nw hz => ⟨z,w,nz,nw,rfl,hz⟩

end
