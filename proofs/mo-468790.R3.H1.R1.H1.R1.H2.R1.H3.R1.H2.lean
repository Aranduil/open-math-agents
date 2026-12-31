import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Shared.PolyAction.Span
section
section
noncomputable section
namespace OAT.PolyAction
open MvPolynomial
variable {K:Type*} [Field K]
lemma span_evalVec_of_test {σ:Type*} [Finite σ] (s:Set (σ→ K)) (d:ℕ)
    (h:∀ p:MvPolynomial σ K,p.totalDegree ≤ d→ (∀ x ∈ s,eval x p = 0)→ p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤:= by
  classical
  by_contra hn
  obtain ⟨f,hf,hmf⟩:= Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v,rfl⟩:= (dotProductEquiv K (Mon σ d)).surjective f
  have hp:= h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs,← Submodule.mem_bot K,← hmf]
    exact ⟨evalVec d x,Submodule.subset_span ⟨x,hx,rfl⟩,rfl⟩)
  have hv:v = 0:= by
    rw [← coeffVec_fromCoeffs v,hp,map_zero]
  exact hf (by rw [hv,map_zero])
variable {σ:Type*} [Finite σ] {d:ℕ}
lemma span_evalVec_grid (s:Set (σ→ K)) (grid:σ→ Finset K)
    (p:MvPolynomial σ K) (hp:p ≠ 0)
    (hd:∀ i,degreeOf i p + d < (grid i).card)
    (hs:∀ x,(∀ i,x i ∈ grid i)→ eval x p ≠ 0→ x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤:= by
  apply span_evalVec_of_test
  intro q hq hv
  have h:p * q = 0:= by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz:eval x p = 0
      · rw [hz,zero_mul]
      rw [hv x (hs x hx hz),mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p:MvPolynomial σ K) (hp:p ≠ 0)
    (hd:Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x:σ→ K | eval x p ≠ 0}) = ⊤:= by
  have hgrid:∃ grid:Finset K,p.totalDegree + d < grid.card:= by
    rcases finite_or_infinite K with h | h
    · let _:= Fintype.ofFinite K
      exact ⟨Finset.univ,by
        simpa only [Finset.card_univ,Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s,hs⟩:= Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s,by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid,hgrid⟩:= hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d:ℕ) :
    Submodule.span K (Set.range (fun x:σ→ K => evalVec d x)) = ⊤:= by
  simpa using span_evalVec_open (d:= d) (1:MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s:Set (σ→ K)}
    (hs:Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x:Mon σ d→ σ→ K,(∀ i,x i ∈ s) ∧
      ∃ b:Module.Basis (Mon σ d) K (Mon σ d→ K),∀ i,b i = evalVec d (x i):= by
  classical
  let b:= Module.Basis.ofSpan hs.ge
  let b':= b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h:∀ i,∃ x ∈ s,evalVec d x = b' i:= by
    intro i
    have hr:Set.range b' ⊆ evalVec d '' s:= by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i,rfl⟩
  choose x hx he using h
  exact ⟨x,hx,b',fun i => (he i).symm⟩
private lemma choose_sample {ι α:Type*} [Nonempty α] [Fintype ι]
    (v:α→ ι→ K) :
    ∃ t:ι→ α,Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)):= by
  obtain ⟨f,hf,hs,_⟩:= Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz:Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι:= by
    rw [Fintype.card_fin,← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩:= Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty),?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨e i,by rw [Function.comp_apply,e.injective.extend_apply,ht]⟩
lemma exists_eval_sample {α:Type*} [Nonempty α] (x:α→ σ→ K) (d:ℕ) :
    ∃ t:Mon σ d→ α,∀ p:MvPolynomial σ K,p.totalDegree ≤ d →
      (∀ i,eval (x (t i)) p = 0)→ (∀ a,eval (x a) p = 0):= by
  obtain ⟨t,ht⟩:= choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f:= dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a,rfl⟩))
  rintro _ ⟨i,rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp,hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V:Type*} [AddCommGroup V] [Module K V]
    (S:Submodule K V) (c:Mon σ d→ V)
    (h:∀ x:σ→ K,(∑ m,evalVec d x m • c m) ∈ S)
    (m:Mon σ d):c m ∈ S:= by
  classical
  have H (u:Mon σ d→ K):(∑ i,u i • c i) ∈ S:= by
    have hu:u ∈ Submodule.span K (Set.range (evalVec d)):= by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x,rfl⟩:= hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply,add_smul,Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply,smul_assoc,Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R:Type*} [CommRing R] [Algebra K R]
    (S:Submodule K R) (p:MvPolynomial σ R)
    (h:∀ x:σ→ K,eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m:σ →₀ ℕ):coeff m p ∈ S:= by
  let d:= max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m,le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d:= d) _ (le_max_right ..),dotProduct_comm] at h
  simp only [Algebra.smul_def,map_evalVec]
  exact h
end OAT.PolyAction
end
end
end

-- CurvePeriods.Frames.Polynomial
section
section
noncomputable section
namespace OAT.CurvePeriods.Frames
open Matrix Module Arith Groups PolyAction
open scoped Kronecker
variable {K σ:Type} [Field K]
section
variable {n:ℕ}
public def succ:Mon σ n × (σ ⊕ Unit)→ Mon σ (n+1)
  | (m,.inr _) => ⟨m.val,Nat.le_succ_of_le m.le⟩
  | (m,.inl j) => ⟨m.val + Finsupp.single j 1,by simpa using m.le⟩
lemma succ_surjective:Function.Surjective (@succ σ n):= by
  rintro ⟨m,h⟩
  by_cases low:m.degree ≤ n
  · exact ⟨(⟨m,low⟩,.inr ()),rfl⟩
  obtain ⟨g,le,gd⟩:= Finsupp.exists_le_degree_eq m n (by omega)
  obtain ⟨a,rfl⟩:= exists_add_of_le le
  rw [map_add,gd] at low h
  have ha:a ∈ Set.range (fun i => Finsupp.single i 1):= by
    rw [Finsupp.range_single_one,Set.mem_ofPred_eq]; omega
  obtain ⟨i,rfl⟩:= ha
  exact ⟨(⟨g,gd.le⟩,.inl i),rfl⟩
variable [Fintype σ] [DecidableEq σ]
variable (σ K) in
public def multiply (n:ℕ):Matrix (Mon σ (n+1)) (Mon σ n × (σ ⊕ Unit)) K :=
  (1:Matrix (Mon σ (n+1)) (Mon σ (n+1)) K).submatrix id succ
lemma multiply_surjective (n:ℕ):Function.Surjective (multiply K σ n).mulVec:= by
  choose t ht using @succ_surjective σ n
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨of (fun i j => if i = t j then 1 else 0),?_⟩
  ext i j
  simp [mul_apply,multiply]
  exact congrArg ((1:Matrix (Mon σ (n+1)) (Mon σ (n+1)) K) i) (ht j)
lemma multiply_eval (x:σ→ K) (n:ℕ) :
    (multiply K σ n)ᵀ *ᵥ evalVec (n+1) x =
      vecTensor (evalVec n x) (Sum.elim x 1):= by
  rw [multiply,transpose_submatrix,transpose_one]
  change ((1:Matrix (Mon σ (n+1)) (Mon σ (n+1)) K) *ᵥ evalVec (n+1) x) ∘ succ = _
  rw [one_mulVec]
  funext ⟨m,j⟩
  cases j <;> simp [succ,evalVec_eq,monoEval_add,vecTensor_apply]
lemma multiply_intertwine [Infinite K] (A:Matrix σ σ K) (n:ℕ) :
    multiply K σ n *
      ((affMat n Aᵀ 0)ᵀ ⊗ₖ fromBlocks A 0 0 (1:Matrix Unit Unit K)) =
    (affMat (n+1) Aᵀ 0)ᵀ * multiply K σ n:= by
  apply transpose_injective
  apply toLin'.injective
  apply LinearMap.ext_on_range (span_evalVec _)
  intro x
  simp only [transpose_mul,transpose_transpose,← kroneckerMap_transpose,fromBlocks_transpose,
    transpose_zero,transpose_one,toLin'_apply,← mulVec_mulVec,multiply_eval,
    affMat_mulVec_evalVec_linear,kronecker_mulVec_vecTensor,fromBlocks_mulVec,
    zero_mulVec,one_mulVec,zero_add,add_zero]
  rfl
end
section
variable [Fintype σ] [DecidableEq σ]
lemma unit_affMat {A:Matrix σ σ K} (h:IsUnit A) (n:ℕ) :
    IsUnit (affMat n A 0) :=
  (AGL.sym n ⟨h.unit,0⟩).isUnit
public def poly (c:Comparison K σ) (n:ℕ):Comparison K (Mon σ n) :=
  .ofUnit (fun v => (affMat n (c.mat v)ᵀ 0)ᵀ) (fun v =>
    (isUnit_transpose _).mpr (unit_affMat ((isUnit_transpose _).mpr (c.unit v)) _))
lemma poly_here [NumberField K] (i:RootI K) (c:Comparison K σ) (v:Place K)
    (n:ℕ) :
    ((poly c n).here i v)ᵀ = affMat n (c.here i v)ᵀ 0:= by
  cases v with
  | fin _ => simp [Comparison.here_fin]
  | inf v =>
    rw [Comparison.here_inf,Comparison.here_inf,poly,Comparison.mat_ofUnit,
      transpose_map,transpose_transpose]
    exact map_affMat_linear _ _ (i.equiv v).symm.toRingHom
lemma poly_zero (c:Comparison K σ):poly c 0 = 1:= by
  apply Comparison.ext
  intro v
  rw [poly,Comparison.mat_ofUnit,Comparison.mat_one]
  apply transpose_injective
  rw [transpose_transpose,transpose_one]
  apply toLin'.injective
  apply LinearMap.ext_on_range (span_evalVec 0)
  intro x
  rw [toLin'_apply,affMat_mulVec_evalVec_linear,toLin'_apply,one_mulVec]
  funext m
  have h:m = 0:= Mon.ext ((Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero m.le))
  simp [h]
public def poly_succ (c:Comparison K σ) (n:ℕ) :
    Projection ((poly c n).prod (c.sum (1:Comparison K Unit))) (poly c (n+1)) where
  mat:= multiply ℚ σ n
  surjective:= multiply_surjective n
  intertwine v:= by
    have e:(multiply ℚ σ n).map (algebraMap ℚ ℂ) = multiply ℂ σ n:= by
      rw [multiply,← submatrix_map,Matrix.map_one _ (map_zero _) (map_one _)]
      rfl
    rw [e,Comparison.mat_prod,Comparison.mat_sum,Comparison.mat_one]
    exact multiply_intertwine _ _
lemma poly_mem {A:CmpFamily K} {c:Comparison K σ} (hc:A.mem c) (n:ℕ) :
    A.mem (poly c n):= by
  induction n with
  | zero => rw [poly_zero]; exact A.one
  | succ n ih => exact A.quot (poly_succ _ _) (A.prod ih (A.sum hc A.one))
end
open MvPolynomial
variable {d L:Type}
public abbrev Dist (d σ:Type) (n:ℕ) (K:Type):= d × Mon σ n→ K
namespace Dist
public def atom (n:ℕ) (z:σ→ K):(d→ K) →ₗ[K] Dist d σ n K :=
  vecTensor.flip (evalVec n z)
lemma atom_apply (n:ℕ) (z:σ→ K) (a:d→ K) :
    atom n z a = vecTensor a (evalVec n z):= rfl
variable [Finite σ] {n:ℕ}
lemma ext_atom [Infinite K] [Finite d] {V:Type} [AddCommGroup V] [Module K V]
    {f g:Dist d σ n K →ₗ[K] V}
    (h:∀ z a,f (atom n z a) = g (atom n z a)) :
    f = g:= by
  apply LinearMap.ext
  intro y
  induction y using vecTensor_induction with
  | tmul a v =>
    have eq:f.comp (vecTensor a) = g.comp (vecTensor a) :=
      LinearMap.ext_on_range (span_evalVec n) (fun z => h z a)
    exact DFunLike.congr_fun eq v
  | add => simp [*]
variable [Field L] [Algebra K L]
variable (K n) in
public def obs (i:d):MvPolynomial σ L →ₗ[L] Dist d σ n K →ₗ[K] L :=
  ∑ m,(LinearMap.proj m ∘ₗ coeffVec n).smulRight
    (Algebra.linearMap K L ∘ₗ LinearMap.proj (i,m))
lemma obs_apply (i:d) (p:MvPolynomial σ L) (y:Dist d σ n K) :
    obs K n i p y = ∑ m,coeffVec n p m * algebraMap K L (y (i,m)):= by
  simp [obs,LinearMap.sum_apply]
lemma obs_atom (i:d) {p:MvPolynomial σ L} (hp:p.totalDegree ≤ n)
    (z:σ→ K) (a:d→ K) :
    obs K n i p (atom n z a) =
      eval (algebraMap K L ∘ z) p * algebraMap K L (a i):= by
  rw [obs_apply,← coeffVec_dotProduct _ hp,dotProduct,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [atom_apply,vecTensor_apply,map_mul,map_evalVec,mul_assoc,mul_comm _ (algebraMap K L _)]
  rfl
public def moment (n:ℕ) :
    MvPolynomial σ K →ₗ[K] Dist d σ n K →ₗ[K] d→ K where
  toFun p:= LinearMap.pi (fun i => obs K n i p)
  map_add' p q:= by ext; simp
  map_smul' a p:= by ext; simp
lemma moment_apply (p:MvPolynomial σ K) (y:Dist d σ n K) (i:d) :
    moment n p y i = obs K n i p y:= rfl
lemma moment_atom {p:MvPolynomial σ K} (hp:p.totalDegree ≤ n)
    (z:σ→ K) (a:d→ K) :
    moment n p (atom n z a) = eval z p • a :=
  funext (fun i => obs_atom i hp z a)
lemma obs_map (i:d) (p:MvPolynomial σ K) (y:Dist d σ n K) :
    obs K n i (p.map (algebraMap K L)) y = algebraMap K L (moment n p y i):= by
  simp [moment_apply,obs_apply,coeffVec_map]
end Dist
section
variable {n:ℕ}
public def mono (m:Mon σ n):MvPolynomial σ K:= monomial m.val 1
lemma degree_mono (m:Mon σ n):(mono (K:= K) m).totalDegree ≤ n :=
  (totalDegree_monomial_le _ _).trans m.le
lemma eval_mono (z:σ→ K) (m:Mon σ n) :
    eval z (mono m) = evalVec n z m:= by
  rw [mono,eval_monomial,one_mul]
  rfl
lemma map_mono [Field L] (f:K →+* L) (m:Mon σ n) :
    MvPolynomial.map f (mono m) = mono m:= by
  rw [mono,map_monomial,map_one,mono]
variable [Finite σ]
lemma sum_mono {p:MvPolynomial σ K} (hp:p.totalDegree ≤ n) :
    ∑ m,coeffVec n p m • mono m = p:= by
  refine Eq.trans ?_ (fromCoeffs_coeffVec hp)
  rw [fromCoeffs_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mono,← map_smul,smul_eq_mul,mul_one]
lemma mem_of_mono (S:Submodule K (MvPolynomial σ K))
    (h:∀ m:Mon σ n,mono m ∈ S)
    {p} (hp:p.totalDegree ≤ n):p ∈ S:= by
  rw [← sum_mono hp]
  exact Submodule.sum_mem _ (fun m _ => S.smul_mem _ (h m))
end
namespace Dist
variable [Finite σ] [Field L] [Algebra K L]
  {n n':ℕ}
lemma obs_mono (i:d) (m:Mon σ n) (y:Dist d σ n K) :
    obs K n i (mono m) y = algebraMap K L (y (i,m)):= by
  classical
  simp [obs_apply,mono,coeffVec_apply,coeff_monomial,Mon.val_injective.eq_iff]
public def shift (n n':ℕ) (r:MvPolynomial σ K) :
    Dist d σ n' K →ₗ[K] Dist d σ n K :=
  LinearMap.pi (fun u => obs K n' u.1 (mono u.2 * r))
variable {r:MvPolynomial σ K}
lemma shift_atom (deg:n + r.totalDegree ≤ n')
    (z:σ→ K) (a:d→ K) :
    shift n n' r (atom n' z a) = atom n z (eval z r • a):= by
  funext ⟨i,m⟩
  change moment n' (mono m * r) (atom n' z a) i = _
  rw [moment_atom ((totalDegree_mul _ _).trans
    ((Nat.add_le_add_right (degree_mono m) _).trans deg)),atom_apply,
    map_mul,eval_mono,vecTensor_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_assoc,mul_comm]
lemma obs_shift (i:d) {q:MvPolynomial σ L} (hq:q.totalDegree ≤ n)
    (r:MvPolynomial σ K) (y:Dist d σ n' K) :
    obs K n i q (shift n n' r y) =
      obs K n' i (q * r.map (algebraMap K L)) y:= by
  rw [← sum_mono hq]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [obs_mono,← map_mono (algebraMap K L),← map_mul,obs_map]
  rfl
lemma moment_shift {q:MvPolynomial σ K} (hq:q.totalDegree ≤ n)
    (r:MvPolynomial σ K) (y:Dist d σ n' K) :
    moment n q (shift n n' r y) = moment n' (q * r) y:= by
  funext i
  rw [moment_apply,moment_apply,obs_shift i hq,Algebra.algebraMap_self,MvPolynomial.map_id]
lemma freeze {b:ℕ} {x:σ→ K} {p:MvPolynomial σ K} {y:Dist d σ n K}
    (h:∀ q:MvPolynomial σ K,q.totalDegree ≤ b→ eval x q = 0 →
      moment n (p * q) y = 0) :
    shift b n p y = atom b x (moment n p y):= by
  funext ⟨i,m⟩
  let q:MvPolynomial σ K:= mono m
  have deg:q.totalDegree ≤ b:= degree_mono m
  have van:= h (q - C (eval x q))
    ((totalDegree_sub _ _).trans (max_le deg (by simp))) (by simp)
  rw [mul_comm,sub_mul,← smul_eq_C_mul,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,sub_eq_zero] at van
  change moment n (q * p) y i = _
  rw [van,atom_apply,vecTensor_apply,Pi.smul_apply,smul_eq_mul,
    show eval x q = evalVec b x m from eval_mono x m,mul_comm]
end Dist
namespace Dist
variable [Fintype σ] [Field L] [Algebra K L]
  (T:Matrix σ σ L)
public def move:MvPolynomial σ K →+* MvPolynomial σ L :=
  (bind₁ (affine T 0)).toRingHom.comp (MvPolynomial.map (algebraMap K L))
lemma move_apply (p:MvPolynomial σ K) :
    move T p = bind₁ (affine T 0) (p.map (algebraMap K L)):= rfl
lemma deg_ex {p:MvPolynomial σ K} {n} (h:p.totalDegree ≤ n) :
    (p.map (algebraMap K L)).totalDegree ≤ n:= by
  rw [← fromCoeffs_coeffVec h,map_fromCoeffs]
  exact totalDegree_fromCoeffs _
lemma deg_move {p:MvPolynomial σ K} {n} (h:p.totalDegree ≤ n) :
    (move T p).totalDegree ≤ n :=
  (totalDegree_bind₁_affine_le ..).trans (deg_ex h)
lemma eval_move (p:MvPolynomial σ K) (z:σ→ L) :
    eval z (move T p) = aeval (T *ᵥ z) p:= by
  have e:(fun i => eval₂Hom (.id L) z (affine T 0 i)) = T *ᵥ z :=
    funext fun i => (eval_affine T 0 z i).trans (by rw [add_zero])
  rw [move_apply,eval,eval₂Hom_bind₁,e,aeval_def]
  exact eval_map ..
variable (K) in
lemma mem_of_move [DecidableEq σ] (u:IsUnit T)
    (S:Submodule L (MvPolynomial σ L))
    {n:ℕ}
    (h:∀ m:Mon σ n,move T (mono (K:= K) m) ∈ S) {p} (hp:p.totalDegree ≤ n) :
    p ∈ S:= by
  obtain ⟨T,rfl⟩:= u
  have ht (m:Mon σ n) :
      mono m ∈ S.comap (bind₁ (affine T.val 0)).toLinearMap:= by
    simpa only [move_apply,map_mono,Submodule.mem_comap,AlgHom.toLinearMap_apply]
      using h m
  have hq:= mem_of_mono _ ht
    ((totalDegree_bind₁_affine_le T⁻¹.val 0 p).trans hp)
  rwa [Submodule.mem_comap,AlgHom.toLinearMap_apply,bind₁_affine_comp,
    Units.inv_mul,mulVec_zero,add_zero,affine_one,bind₁_X_left,
    AlgHom.id_apply] at hq
variable [Fintype d] (P:d→ MvPolynomial σ K)
public def series (n:ℕ):MvPolynomial σ L →ₗ[L] Dist d σ n K →ₗ[K] L :=
  ∑ i,obs K n i ∘ₗ LinearMap.mulLeft L (move T (P i))
variable {n:ℕ}
lemma series_apply (q) (y:Dist d σ n K) :
    series T P n q y =
      ∑ i,obs K n i (move T (P i) * q) y:= by
  simp only [series,LinearMap.sum_apply]
  rfl
lemma series_atom (q:MvPolynomial σ L)
    (deg:∀ i,(P i).totalDegree + q.totalDegree ≤ n)
    (z:σ→ K) (a:d→ K) :
    series T P n q (atom n z a) =
      eval (algebraMap K L ∘ z) q *
        ∑ i,aeval (T *ᵥ (algebraMap K L ∘ z)) (P i) *
          algebraMap K L (a i):= by
  rw [series_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_atom,map_mul,eval_move,← mul_assoc,mul_comm (aeval _ _)]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (deg_move T le_rfl) _).trans (deg i))
lemma series_shift (q:MvPolynomial σ L)
    (deg:∀ i,(P i).totalDegree + q.totalDegree ≤ n)
    (n':ℕ) (r:MvPolynomial σ K) :
    (series T P n q).comp (shift n n' r) =
      series T P n' (q * r.map (algebraMap K L)):= by
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply,series_apply,series_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_shift,mul_assoc]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (deg_move T le_rfl) _).trans (deg i))
variable [DecidableEq d]
variable (d) in
public def block (n:ℕ):Matrix (d × Mon σ n) (d × Mon σ n) L :=
  (1:Matrix d d L) ⊗ₖ affMat n T 0
lemma unit_block [DecidableEq σ] (h:IsUnit T) :
    IsUnit (block d T n) :=
  Matrix.IsUnit.kronecker isUnit_one (unit_affMat h _)
lemma row_series {J:Type} [Finite J] (w:J→ ℝ) (R:Matrix J (d × Mon σ n) K)
    (j:J) (p:MvPolynomial σ K)
    (deg:∀ i,(P i * p).totalDegree ≤ n)
    (e:∀ i m,R j (i,m) = coeffVec n (P i * p) m) :
    (Tests.ofMatrix K (R.map (algebraMap K L) * block d T n) w).row j =
      series T P n (move T p):= by
  apply LinearMap.ext
  intro y
  rw [Tests.ofMatrix_apply,mulVec,dotProduct,Fintype.sum_prod_type,series_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  congr 1
  rw [← map_mul,move_apply,coeffVec_bind₁_affine _ _ (deg_ex (deg i)),coeffVec_map]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,block,map_apply,
    kroneckerMap_apply,one_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,e]
  rfl
end Dist
end OAT.CurvePeriods.Frames
end
end
end

-- Exponential.CM.Type
section
section
noncomputable section
namespace OAT.Exponential
open NumberField
open scoped Classical
public structure CMType (E:Type*) [Field E] where
  carrier:Set (E →+* ℂ)
  star_mem_iff_carrier:∀ x,star x ∈ carrier ↔ x ∉ carrier
namespace CMType
variable {E F:Type*} [Field E] [Field F]
public instance:SetLike (CMType E) (E →+* ℂ) where
  coe:= carrier
  coe_injective:= by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl
lemma ext {p q:CMType E} (h:∀ x,x ∈ p ↔ x ∈ q):p = q :=
  SetLike.ext h
@[simp] lemma mem_mk (s:Set (E →+* ℂ)) (h) (x:E →+* ℂ) :
    x ∈ mk s h ↔ x ∈ s:= Iff.rfl
@[simp] lemma star_mem_iff (p:CMType E) (x) :
    star x ∈ p ↔ x ∉ p :=
  p.star_mem_iff_carrier x
public instance:Compl (CMType E) where
  compl p:= ⟨(p:Set (E →+* ℂ))ᶜ,fun x => not_congr (p.star_mem_iff x)⟩
@[simp] lemma mem_compl (p:CMType E) (x):x ∈ pᶜ ↔ x ∉ p :=
  Iff.rfl
@[simp] lemma compl_compl (p:CMType E):pᶜᶜ = p :=
  ext fun _ => not_not
public def pull (p:CMType E) (f:E →+* F):CMType F where
  carrier:= {x | x.comp f ∈ p}
  star_mem_iff_carrier x:= p.star_mem_iff (x.comp f)
@[simp] lemma mem_pull (p:CMType E) (f:E →+* F) (x) :
    x ∈ p.pull f ↔ x.comp f ∈ p :=
  Iff.rfl
lemma pull_conj [NumberField E] [IsCMField E] (p:CMType E) :
    p.pull (IsCMField.complexConj E) = pᶜ:= by
  apply CMType.ext; intro x
  rw [mem_pull,mem_compl,← star_mem_iff]
  congr! 1
  ext
  simp [RingHom.star_apply]
public def delta (p:CMType E) (x:E →+* ℂ):ℤ:= if x ∈ p then 1 else 0
lemma delta_of_mem {p:CMType E} {x} (h:x ∈ p):p.delta x = 1 :=
  if_pos h
lemma delta_of_notMem {p:CMType E} {x} (h:x ∉ p):p.delta x = 0 :=
  if_neg h
@[simp] lemma delta_star (p:CMType E) (x):p.delta (star x) = 1 - p.delta x:= by
  by_cases x ∈ p <;> simp [delta, *]
@[simp] lemma delta_compl (p:CMType E):pᶜ.delta = 1 - p.delta:= by
  funext x
  by_cases x ∈ p <;> simp [delta, *]
@[simp] lemma delta_pull (p:CMType E) (f:E →+* F) (x) :
    (p.pull f).delta x = p.delta (x.comp f):= by
  simp [delta]
lemma delta_injective:Function.Injective (delta (E:= E)):= by
  intro p q e
  apply CMType.ext; intro x
  have:= congrFun e x
  simp only [delta] at this
  split_ifs at this <;> simp_all
public def weight (p:CMType E) (x:E →+* ℂ):ℂ :=
  if x ∈ p then Complex.I else -Complex.I
lemma weight_of_mem {p:CMType E} {x} (h:x ∈ p):p.weight x = Complex.I :=
  if_pos h
lemma weight_of_notMem {p:CMType E} {x} (h:x ∉ p) :
    p.weight x = -Complex.I :=
  if_neg h
@[simp] lemma weight_star (p:CMType E) (x):p.weight (star x) = -p.weight x:= by
  by_cases x ∈ p <;> simp [weight, *]
@[simp] lemma weight_compl (p:CMType E):pᶜ.weight = -p.weight:= by
  funext x
  by_cases x ∈ p <;> simp [weight, *]
@[simp] lemma weight_pull (p:CMType E) (f:E →+* F) (x) :
    (p.pull f).weight x = p.weight (x.comp f):= by
  simp [weight]
@[simp] lemma conj_weight (p:CMType E) (x) :
    starRingEnd ℂ (p.weight x) = -p.weight x:= by
  unfold weight
  split <;> simp
@[simp] lemma weight_ne_zero (p:CMType E) (x):p.weight x ≠ 0:= by
  unfold weight
  split <;> simp
@[simp] lemma weight_mul_weight (p:CMType E) (x):p.weight x * p.weight x = -1:= by
  unfold weight
  split <;> simp
lemma weight_injective:Function.Injective (weight (E:= E)):= by
  intro p q e
  apply CMType.ext; intro x
  have:= congrFun e x
  simp only [weight] at this
  split_ifs at this <;> simp_all
  all_goals have:= congrArg Complex.im this; norm_num at this
lemma weight_eq (p:CMType E) (x):p.weight x = (2 * (p.delta x:ℂ) - 1) * Complex.I:= by
  unfold weight delta
  split <;> push_cast <;> ring
lemma weight_rectangle {p q r s:CMType E} (h:p.delta + q.delta = r.delta + s.delta) :
    p.weight + q.weight = r.weight + s.weight:= by
  funext x
  have h':(p.delta x:ℂ) + (q.delta x:ℂ) = (r.delta x:ℂ) + (s.delta x:ℂ):= by
    exact_mod_cast show p.delta x + q.delta x = _ from congrFun h x
  simp only [Pi.add_apply,weight_eq]
  linear_combination 2 * Complex.I * h'
open InfinitePlace
public instance [NumberField E]:Finite (CMType E) :=
  Finite.of_injective carrier SetLike.coe_injective
private lemma place_star (x:E →+* ℂ) :
    InfinitePlace.mk (star x) = InfinitePlace.mk x :=
  mk_conjugate_eq x
public instance [IsTotallyComplex E]:Nonempty (CMType E):= by
  exact ⟨⟨{x | (InfinitePlace.mk x).embedding = x},fun x => by
    have ne:star x ≠ x:= IsTotallyComplex.complexEmbedding_not_isReal x
    simp only [Set.mem_ofPred_eq,place_star]
    rcases embedding_mk_eq x with h | h
    · simp [h,Ne.symm ne]
    · change _ = star x at h
      simp [h,ne]⟩⟩
lemma exists_mem [IsTotallyComplex E] (x:E →+* ℂ):∃ p:CMType E,x ∈ p:= by
  obtain ⟨p⟩:Nonempty (CMType E):= inferInstance
  by_cases h:x ∈ p
  · exact ⟨p,h⟩
  · exact ⟨pᶜ,h⟩
public def equivPlace (p:CMType E):p ≃ InfinitePlace E :=
  Equiv.ofBijective (fun x => InfinitePlace.mk x.1) (by
    constructor
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
      change x ∈ p at hx
      change y ∈ p at hy
      rcases mk_eq_iff.mp e with rfl|rfl
      · rfl
      · exact False.elim ((p.star_mem_iff x).mp hy hx)
    · intro i
      by_cases h:i.embedding ∈ p
      · exact ⟨⟨_,h⟩,i.mk_embedding⟩
      · exact ⟨⟨_,(p.star_mem_iff _).mpr h⟩,(place_star _).trans i.mk_embedding⟩)
@[simp] lemma equivPlace_apply (p:CMType E) (x) :
    p.equivPlace x = InfinitePlace.mk x.1:= rfl
@[simp] lemma place_equivPlace_symm (p:CMType E) (i) :
    InfinitePlace.mk (p.equivPlace.symm i).1 = i :=
  p.equivPlace.apply_symm_apply _
public def twist (p:CMType E) (S:Set (InfinitePlace E)):CMType E where
  carrier:= {x | InfinitePlace.mk x ∈ S ↔ x ∉ p}
  star_mem_iff_carrier x:= by simp; tauto
lemma mem_twist (p:CMType E) (S) (x) :
    x ∈ p.twist S ↔ (InfinitePlace.mk x ∈ S ↔ x ∉ p):= Iff.rfl
@[simp] lemma twist_empty (p:CMType E):p.twist ∅ = p:= by
  apply CMType.ext; intro x
  simp [mem_twist]
public def flip (p:CMType E) (i:InfinitePlace E):CMType E :=
  p.twist {i}
lemma mem_flip (p:CMType E) (i) (x) :
    x ∈ p.flip i ↔ (InfinitePlace.mk x = i ↔ x ∉ p):= Iff.rfl
lemma flip_rectangle (p:CMType E) {S i} (hi:i ∉ S) :
    (p.twist (insert i S)).delta + p.delta = (p.twist S).delta + (p.flip i).delta:= by
  funext x
  by_cases e:InfinitePlace.mk x = i
  · simp [delta,mem_twist,mem_flip,e,hi,add_comm]
  · simp [delta,mem_twist,mem_flip,e]
lemma ext_on_type (p:CMType E) {q r:CMType E} (h:∀ x ∈ p,x ∈ q ↔ x ∈ r):q = r:= by
  apply CMType.ext; intro x
  by_cases hx:x ∈ p
  · exact h x hx
  · apply not_iff_not.mp
    simpa using h _ ((p.star_mem_iff _).mpr hx)
lemma twist_to (p q:CMType E) :
    p.twist {i | (p.equivPlace.symm i).1 ∉ q} = q:= by
  apply ext_on_type p
  intro x hx
  have e:p.equivPlace.symm (InfinitePlace.mk x) = ⟨x,hx⟩ :=
    p.equivPlace.symm_apply_apply ⟨x,hx⟩
  simp [mem_twist,hx,e]
lemma linearize [NumberField E] [IsTotallyComplex E] {A:Type*} [AddCommGroup A]
    (x:E →+* ℂ) (ν:CMType E→ A) (T:A)
    (pol:∀ p,ν p + ν pᶜ = T)
    (rect:∀ p q r s,x ∈ p→ x ∈ q→ x ∈ r→ x ∈ s →
      p.delta + q.delta = r.delta + s.delta→ ν p + ν q = ν r + ν s) :
    ∃ L:((E →+* ℂ)→ ℤ) →+ A,(∀ p,L p.delta = ν p) ∧ L 1 = T:= by
  obtain ⟨p,hx⟩:= exists_mem x
  let d i:= ν (p.flip i) - ν p
  have formula (S:Finset (InfinitePlace E)) (hs:InfinitePlace.mk x ∉ S) :
      ν (p.twist S) = ν p + ∑ i ∈ S,d i:= by
    induction S using Finset.induction with
    | empty => simp
    | @insert i S h ih =>
      obtain ⟨hn,hn'⟩:= not_or.mp (mt Finset.mem_insert.mpr hs)
      rw [Finset.sum_insert h,Finset.coe_insert]
      apply add_right_cancel (b:= ν p)
      rw [rect _ _ _ _ _ hx _ _ (p.flip_rectangle (S:= (S:Set _)) h),ih hn']
      · unfold d
        abel
      · simp [mem_twist,hx,hn,hn']
      · simp [mem_twist,hx,hn']
      · simp [mem_flip,hx,hn]
  let y i:= (p.equivPlace.symm i).1
  let L:((E →+* ℂ)→ ℤ) →+ A:= {
    toFun:= fun f =>
      f x • ν p + f (star x) • (T - ν p) + ∑ i,(f x - f (y i)) • d i
    map_zero':= by simp
    map_add':= by
      intro f g
      simp only [Pi.add_apply,add_sub_add_comm,add_smul,Finset.sum_add_distrib]
      abel }
  have h1:L 1 = T:= by simp [L]
  refine ⟨L,?_,h1⟩
  have hol (q:CMType E) (hq:x ∈ q):L q.delta = ν q:= by
    let S:= Finset.univ.filter (fun i => y i ∉ q)
    have hs:InfinitePlace.mk x ∉ S:= by
      have e:y (InfinitePlace.mk x) = x :=
        congrArg Subtype.val (p.equivPlace.symm_apply_apply ⟨x,hx⟩)
      simp [S,e,hq]
    have te:p.twist S = q:= by simp [S,y,twist_to]
    have h:= formula S hs
    rw [te] at h
    simp [L,delta_of_mem hq,h,S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases y i ∈ q <;> simp [delta, *]
  intro q
  by_cases h:x ∈ q
  · exact hol q h
  apply add_right_cancel (b:= ν qᶜ)
  rw [pol,← hol qᶜ h,← map_add]
  simp [h1]
open Matrix
variable {n:Type*} [Fintype n]
public def Pure (p:CMType E) (J:Matrix n n ℝ) (v:n→ E):Prop :=
  ∀ x:E →+* ℂ,(J.map Complex.ofReal) *ᵥ (x ∘ v) = p.weight x • (x ∘ v)
variable {p:CMType E} {J:Matrix n n ℝ} {v w:n→ E}
lemma comp_ne_zero (x:E →+* ℂ) {n:Type*} {v:n→ E} (hv:v ≠ 0) :
    x ∘ v ≠ 0:= by
  intro h
  apply hv
  funext i
  exact (map_eq_zero x).mp (congrFun h i)
lemma Pure.unique (h:p.Pure J v) {q} (h':q.Pure J v) (ne:v ≠ 0):p = q:= by
  apply weight_injective
  funext x
  exact smul_left_injective ℂ (comp_ne_zero x ne) ((h x).symm.trans (h' x))
lemma Pure.pull (h:p.Pure J v) (f:E →+* F):(p.pull f).Pure J (f ∘ v):= by
  intro x
  rw [weight_pull]
  exact h (x.comp f)
lemma Pure.conj [NumberField E] [IsCMField E] (h:p.Pure J v) :
    pᶜ.Pure J (IsCMField.complexConj E ∘ v):= by
  rw [← pull_conj]
  exact h.pull _
lemma Pure.zero (p:CMType E) (J:Matrix n n ℝ):p.Pure J 0:= by
  intro x
  rw [show ⇑x ∘ (0:n→ E) = 0 from funext fun _ => map_zero _]
  simp
lemma Pure.add (hv:p.Pure J v) (hw:p.Pure J w):p.Pure J (v + w):= by
  intro x
  rw [show ⇑x ∘ (v + w) = (x ∘ v) + (x ∘ w) from funext fun _ => map_add _ _ _]
  rw [mulVec_add,hv x,hw x,smul_add]
lemma Pure.smul (h:p.Pure J v) (a:E):p.Pure J (a • v):= by
  intro x
  rw [show ⇑x ∘ (a • v) = x a • (x ∘ v) from funext fun _ => map_mul _ _ _]
  rw [mulVec_smul,h x,smul_comm]
lemma Pure.neg_structure (h:p.Pure J v):pᶜ.Pure (-J) v:= by
  intro x
  rw [show (-J).map Complex.ofReal = -(J.map Complex.ofReal) by ext; simp]
  rw [neg_mulVec,h x,weight_compl,Pi.neg_apply,neg_smul]
end CMType
end OAT.Exponential
end
end
end

-- Exponential.CM.Basis
section
section
noncomputable section
namespace OAT.Exponential
open Module Matrix NumberField
variable {n E:Type*} [Fintype n] [Field E] [NumberField E]
lemma sum_embeddings (r:E) :
    ∑ x:E →+* ℂ,x r = Algebra.trace ℚ E r :=
  ((RingHom.equivRatAlgHom E ℂ).sum_comp (fun x:E →ₐ[ℚ] ℂ => x r)).trans
    (trace_eq_sum_embeddings ℂ).symm
lemma sum_embeddings_smul [DecidableEq n] (b:Basis n ℚ E) (z:n→ ℂ) :
    ∑ x:E →+* ℂ,((x ∘ b.traceDual) ⬝ᵥ z) • (x ∘ b) = z:= by
  funext i
  simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm _ (z _),← map_mul,← Finset.sum_mul,sum_embeddings]
  simp [apply_ite Rat.cast]
public def embBasis (b:Basis n ℚ E):Basis (E →+* ℂ) ℂ (n→ ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (fun x => x ∘ b) (by
    classical
    intro z _
    rw [← sum_embeddings_smul b z]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self x))))
    (by rw [Embeddings.card,finrank_pi,finrank_eq_card_basis b])
@[simp] lemma embBasis_apply (b:Basis n ℚ E) (x) :
    embBasis b x = x ∘ b:= by simp [embBasis]
lemma embBasis_repr [DecidableEq n] (b:Basis n ℚ E) (z) (x) :
    (embBasis b).repr z x = (x ∘ b.traceDual) ⬝ᵥ z:= by
  have h:= (embBasis b).repr_sum_self (fun y => (y ∘ b.traceDual) ⬝ᵥ z)
  simpa [sum_embeddings_smul] using congrFun h x
open scoped Classical in
lemma dotProduct_embeddings_traceDual [DecidableEq n] (b:Basis n ℚ E)
    (x y:E →+* ℂ) :
    (x ∘ b.traceDual) ⬝ᵥ (y ∘ b) = if y = x then 1 else 0:= by
  rw [← embBasis_repr,← embBasis_apply b y,Basis.repr_self,Finsupp.single_apply]
lemma comp_basis_ne_zero (b:Basis n ℚ E) (x:E →+* ℂ):x ∘ b ≠ 0:= by
  simpa using (embBasis b).ne_zero x
lemma exists_basis_of_embeddings (v:n→ E)
    (B:Basis (E →+* ℂ) ℂ (n→ ℂ)) (h:∀ x,B x = x ∘ v) :
    ∃ b:Basis n ℚ E,⇑b = v:= by
  classical
  have card:Fintype.card n = finrank ℚ E:= by
    rw [← Embeddings.card E ℂ,← finrank_eq_card_basis B,finrank_pi]
  have:Nonempty n:= Fintype.card_pos_iff.mp (card.symm ▸ finrank_pos)
  suffices li:LinearIndependent ℚ v from
    ⟨basisOfLinearIndependentOfCardEqFinrank li card,by simp⟩
  refine Fintype.linearIndependent_iff.mpr (fun c hc i => ?_)
  let w:= fun j => (c j:ℂ)
  have zero (x):w ⬝ᵥ B x = 0:= by
    rw [h]
    simpa [dotProduct,w,Rat.smul_def] using congrArg x hc
  have hz:w i = 0:= by
    rw [← dotProduct_single_one w,← B.sum_repr (Pi.single i 1)]
    simp only [dotProduct_sum,dotProduct_smul,zero,smul_zero,Finset.sum_const_zero]
  exact_mod_cast show (c i:ℂ) = 0 from hz
variable [DecidableEq n]
public def dualAction (b:Basis n ℚ E):E →+* Matrix n n ℚ where
  toFun r:= (Algebra.leftMulMatrix b r)ᵀ
  map_one':= by simp
  map_zero':= by simp
  map_mul' r s:= by rw [mul_comm r s,map_mul,transpose_mul]
  map_add' _ _:= by simp
lemma dualAction_apply (b:Basis n ℚ E) (r i j) :
    dualAction b r i j = b.repr (r * b i) j :=
  Algebra.leftMulMatrix_eq_repr_mul b r j i
lemma dualAction_mulVec (b:Basis n ℚ E) (r) (x:E →+* ℂ) :
    (dualAction b r).map Rat.cast *ᵥ (x ∘ b) = x r • (x ∘ b):= by
  funext i
  simpa [mulVec,dotProduct,dualAction_apply,Rat.smul_def] using
    congrArg x (b.sum_repr (r * b i))
lemma dualAction_eq_leftMul_traceDual (b:Basis n ℚ E) (r) :
    dualAction b r = Algebra.leftMulMatrix b.traceDual r:= by
  ext i j
  calc
    _ = b.traceDual.traceDual.repr (r * b i) j:= by
      rw [dualAction_apply,Basis.traceDual_traceDual]
    _ = _:= by
      rw [Algebra.leftMulMatrix_eq_repr_mul,Basis.traceDual_repr_apply,
        Basis.traceDual_repr_apply,Algebra.traceForm_apply,Algebra.traceForm_apply,
        mul_right_comm]
lemma exists_basis_action_row (α:E →+* Matrix n n ℚ)
    (card:Fintype.card n = finrank ℚ E) (u:n→ ℚ) (hu:u ≠ 0) :
    ∃ b:Basis n ℚ E,dualAction b = α ∧ ⇑(b.repr 1) = u:= by
  let f:E →ₗ[ℚ] (n→ ℚ):= {
    toFun:= fun r => u ᵥ* α r
    map_add':= by intro; simp [vecMul_add]
    map_smul':= by intro r s; rw [map_rat_smul,vecMul_smul]; rfl }
  have inj:Function.Injective f:= by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro r hr
    by_contra ne
    apply hu
    change u ᵥ* α r = 0 at hr
    have h:= congrArg (· ᵥ* α (r⁻¹)) hr
    simpa [vecMul_vecMul,← map_mul,ne] using h
  let e:= LinearEquiv.ofInjectiveOfFinrankEq f inj (by rw [finrank_pi,card])
  let b:= Basis.ofEquivFun e
  have eq (r):⇑(b.repr r) = u ᵥ* α r:= by rfl
  refine ⟨b,?_,by simp [eq]⟩
  ext r i j
  rw [dualAction_apply,eq,mul_comm,map_mul,← vecMul_vecMul,← eq,Basis.repr_self]
  simp [vecMul,dotProduct,Finsupp.single_apply]
lemma exists_dualAction (α:E →+* Matrix n n ℚ) (card:Fintype.card n = finrank ℚ E) :
    ∃ b:Basis n ℚ E,dualAction b = α:= by
  have:Nonempty n:= Fintype.card_pos_iff.mp (card.symm ▸ finrank_pos)
  obtain ⟨b,h,_⟩:= exists_basis_action_row α card 1 one_ne_zero
  exact ⟨b,h⟩
namespace CMType
open scoped Classical
variable (b:Basis n ℚ E)
lemma ext_matrix {m:Type*} {A B:Matrix m n ℂ}
    (h:∀ x:E →+* ℂ,A *ᵥ (x ∘ b) = B *ᵥ (x ∘ b)):A = B:= by
  apply Matrix.toLin'.injective
  refine (embBasis b).ext (fun x => ?_)
  rw [embBasis_apply]
  exact h x
public def spectral:((E →+* ℂ)→ ℂ) →ₐ[ℂ] Matrix n n ℂ :=
  ((toLinAlgEquiv (embBasis b)).trans toLinAlgEquiv'.symm).toAlgHom.comp
    (diagonalAlgHom ℂ)
lemma spectral_mulVec (d) (x:E →+* ℂ) :
    spectral b d *ᵥ (x ∘ b) = d x • (x ∘ b):= by
  rw [← embBasis_apply]
  change toLinAlgEquiv' (toLinAlgEquiv'.symm
    (toLin (embBasis b) (embBasis b) (diagonal d))) _ = _
  rw [AlgEquiv.apply_symm_apply,toLin_self]
  simp [diagonal]
lemma spectral_eq_iff {d A} :
    spectral b d = A ↔ ∀ x:E →+* ℂ,A *ᵥ (x ∘ b) = d x • (x ∘ b):= by
  constructor
  · rintro rfl; exact spectral_mulVec b d
  · intro h; apply ext_matrix b; intro x; rw [spectral_mulVec,h]
lemma spectral_injective:Function.Injective (spectral b):= by
  intro d d' e
  funext x
  apply smul_left_injective ℂ (comp_basis_ne_zero b x)
  exact (spectral_mulVec b d x).symm.trans (e.symm ▸ spectral_mulVec b d' x)
lemma spectral_eval (r):spectral b (fun x => x r) = (dualAction b r).map Rat.cast :=
  (spectral_eq_iff b).mpr (dualAction_mulVec b r)
lemma repr_mulVec_spectral (d) (z) (x) :
    (embBasis b).repr (spectral b d *ᵥ z) x = d x * (embBasis b).repr z x:= by
  let B:= embBasis b
  have h y:spectral b d *ᵥ B y = d y • B y:= by
    rw [show B y = y ∘ b by simp [B]]
    exact spectral_mulVec b d y
  have eq:spectral b d *ᵥ z = ∑ y,(d y * B.repr z y) • B y:= by
    conv_lhs => rw [← B.sum_repr z,mulVec_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [mulVec_smul,h,smul_smul,mul_comm]
  rw [eq]
  exact congrFun (B.repr_sum_self (fun y => d y * B.repr z y)) x
lemma spectral_single (x:E →+* ℂ) :
    spectral b (Pi.single x 1) = vecMulVec (x ∘ b) (x ∘ b.traceDual):= by
  apply (spectral_eq_iff b).mpr
  intro y
  rw [vecMulVec_mulVec,dotProduct_embeddings_traceDual,op_smul_eq_smul]
  by_cases h:y = x <;> simp [h]
lemma spectral_sum_rankOne (d) :
    spectral b d = ∑ x,d x • vecMulVec (x ∘ b) (x ∘ b.traceDual):= by
  simp_rw [← spectral_single,← map_smul,← map_sum]
  congr 1
  funext x
  simp [Finset.sum_apply,Pi.single_apply]
lemma projector_sum_dualAction (x:E →+* ℂ) :
    vecMulVec (x ∘ b) (x ∘ b.traceDual) =
      ∑ i,x (b.traceDual i) • (dualAction b (b i)).map Rat.cast:= by
  simp_rw [← spectral_single,← spectral_eval,← map_smul,← map_sum]
  congr 1
  funext y
  rw [Pi.single_apply,← dotProduct_embeddings_traceDual b,Finset.sum_apply]
  rfl
lemma dual_eigenline {z:n→ ℂ} {x:E →+* ℂ}
    (h:∀ r,(dualAction b r).map Rat.cast *ᵥ z = x r • z) :
    z = (embBasis b).repr z x • (x ∘ b):= by
  have e:vecMulVec (x ∘ b) (x ∘ b.traceDual) *ᵥ z = z:= by
    rw [projector_sum_dualAction,sum_mulVec]
    simp_rw [smul_mulVec,h,smul_smul,← Finset.sum_smul]
    rw [show (∑ i,x (b.traceDual i) * x (b i)) = 1 by
      simpa [dotProduct] using dotProduct_embeddings_traceDual b x x]
    exact one_smul _ _
  rw [vecMulVec_mulVec,op_smul_eq_smul,← embBasis_repr] at e
  exact e.symm
lemma dual_eigenline_row {u:n→ ℂ} {x:E →+* ℂ}
    (h:∀ r,u ᵥ* (dualAction b r).map Rat.cast = x r • u) :
    u = (u ⬝ᵥ (x ∘ b)) • (x ∘ b.traceDual):= by
  rw [dotProduct_comm]
  have e:(embBasis b.traceDual).repr u x = (x ∘ b) ⬝ᵥ u:= by
    rw [embBasis_repr,Basis.traceDual_traceDual]
  rw [← e]
  apply dual_eigenline
  intro r
  rw [show dualAction b.traceDual r = (dualAction b r)ᵀ by
    rw [dualAction_eq_leftMul_traceDual b]; rfl]
  rw [transpose_map,mulVec_transpose,h]
public def spectralCoord (A:Matrix n n ℂ) (x:E →+* ℂ):ℂ :=
  (embBasis b).repr (A *ᵥ (x ∘ b)) x
@[simp] lemma spectralCoord_spectral (d):spectralCoord b (spectral b d) = d:= by
  funext x
  rw [spectralCoord,repr_mulVec_spectral,← embBasis_apply,Basis.repr_self,
    Finsupp.single_eq_same,mul_one]
lemma spectral_of_commute {A:Matrix n n ℂ}
    (h:∀ r,Commute ((dualAction b r).map Rat.cast) A) :
    spectral b (spectralCoord b A) = A:= by
  apply (spectral_eq_iff b).mpr
  intro x
  apply dual_eigenline
  intro r
  rw [mulVec_mulVec,(h r).eq,← mulVec_mulVec,dualAction_mulVec,mulVec_smul]
lemma commute_iff_mem_range (A:Matrix n n ℂ) :
    (∀ r,Commute ((dualAction b r).map Rat.cast) A) ↔ A ∈ (spectral b).range:= by
  constructor
  · intro h; exact ⟨_,spectral_of_commute b h⟩
  · rintro ⟨d,rfl⟩ r
    rw [← spectral_eval]
    exact (Commute.all _ _).map _
lemma spectralCoord_map (A:Matrix n n ℂ) (σ:ℂ →+* ℂ) (x) :
    spectralCoord b (A.map σ) (σ.comp x) = σ (spectralCoord b A x):= by
  rw [spectralCoord,spectralCoord,embBasis_repr,embBasis_repr,σ.map_dotProduct,
    show σ ∘ (A *ᵥ (x ∘ b)) = (A.map σ) *ᵥ (σ.comp x ∘ b) from funext (σ.map_mulVec _ _)]
  rfl
lemma map_spectral (σ:ℂ ≃+* ℂ) {d e:(E →+* ℂ)→ ℂ}
    (h:∀ x,e (σ.toRingHom.comp x) = σ (d x)):(spectral b d).map σ = spectral b e:= by
  symm
  apply (spectral_eq_iff b).mpr
  intro y
  obtain ⟨x,rfl⟩:∃ x,σ.toRingHom.comp x = y:= by
    refine ⟨σ.symm.toRingHom.comp y,?_⟩
    ext; simp
  rw [h]
  funext i
  change ((spectral b d).map σ.toRingHom *ᵥ (σ.toRingHom ∘ x ∘ b)) i = _
  rw [← RingHom.map_mulVec,spectral_mulVec,Pi.smul_apply]
  exact map_mul σ _ _
variable {J:Matrix n n ℝ}
lemma basis_pure_iff_spectral (p:CMType E) :
    p.Pure J b ↔ spectral b p.weight = J.map Complex.ofReal :=
  (spectral_eq_iff b).symm
omit [DecidableEq n] in
private lemma real_commute_iff_complex (M:Matrix n n ℚ) :
    Commute (M.map Rat.cast) J ↔ Commute (M.map Rat.cast) (J.map Complex.ofReal):= by
  have h:(M.map Rat.cast).map Complex.ofRealHom = M.map Rat.cast:= by ext; simp
  unfold Commute SemiconjBy
  rw [← (Matrix.map_injective Complex.ofRealHom.injective).eq_iff,
    Matrix.map_mul,Matrix.map_mul,h]
  rfl
lemma commute_of_basis_pure {p:CMType E} (h:p.Pure J b) (r) :
    Commute ((dualAction b r).map Rat.cast) J :=
  (real_commute_iff_complex _).mpr ((commute_iff_mem_range b _).mpr
    ⟨_,(basis_pure_iff_spectral b p).mp h⟩ r)
lemma spectralCoord_real_star (x) :
    spectralCoord b (J.map Complex.ofReal) (star x) =
      starRingEnd ℂ (spectralCoord b (J.map Complex.ofReal) x):= by
  rw [← spectralCoord_map]
  have e:(J.map Complex.ofReal).map (starRingEnd ℂ) = J.map Complex.ofReal:= by ext; simp
  rw [e]
  rfl
lemma sq_eq_neg_one_iff_map :
    J * J = -1 ↔ J.map Complex.ofReal * J.map Complex.ofReal = -1:= by
  let f:= (Complex.ofRealHom.mapMatrix (m:= n))
  have he:Function.Injective f:= Matrix.map_injective Complex.ofRealHom.injective
  rw [← he.eq_iff,map_mul,map_neg,map_one]
  rfl
lemma exists_basis_pure (h:∀ r,Commute ((dualAction b r).map Rat.cast) J)
    (hJ:J * J = -1):∃ p:CMType E,p.Pure J b:= by
  let d:= spectralCoord b (J.map Complex.ofReal)
  have ed:spectral b d = J.map Complex.ofReal :=
    spectral_of_commute b (fun r => (real_commute_iff_complex _).mp (h r))
  have sq:d * d = -1:= by
    apply spectral_injective b
    rw [map_mul,ed,map_neg,map_one]
    exact sq_eq_neg_one_iff_map.mp hJ
  have cases (x):d x = Complex.I ∨ d x = -Complex.I:= by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [Complex.I_sq,pow_two]
    exact congrFun sq x
  have ne:-Complex.I ≠ Complex.I:= by
    intro hn
    have:= congrArg Complex.im hn
    norm_num at this
  have es (x):d (star x) = Complex.I ↔ d x ≠ Complex.I:= by
    have conj:d (star x) = starRingEnd ℂ (d x):= spectralCoord_real_star b x
    rcases cases x with h'|h' <;> simp [conj,h',ne]
  let p:CMType E:= ⟨{x | d x = Complex.I},es⟩
  refine ⟨p,(basis_pure_iff_spectral b p).mpr ?_⟩
  have w:p.weight = d:= by
    funext x
    rcases cases x with h'|h' <;> simp [weight,p,h',ne]
  rw [w,ed]
lemma sq_of_basis_pure {p:CMType E} (h:p.Pure J b) :
    J * J = -1:= by
  have sq:p.weight * p.weight = -1:= funext p.weight_mul_weight
  rw [sq_eq_neg_one_iff_map,← (basis_pure_iff_spectral b p).mp h,← map_mul,sq,map_neg,
    map_one]
public def structureMatrix (p:CMType E):Matrix n n ℝ :=
  (spectral b p.weight).map Complex.re
lemma basis_pure_structureMatrix (p:CMType E) :
    p.Pure (structureMatrix b p) b:= by
  have e:(spectral b p.weight).map (starRingEnd ℂ) = spectral b p.weight:= by
    apply map_spectral b Complex.conjAe.toRingEquiv
    intro x
    change p.weight (star x) = starRingEnd ℂ _
    simp
  apply (basis_pure_iff_spectral b p).mpr
  ext i j
  have ec:= congrArg (fun M => Complex.im (M i j)) e
  simp at ec
  simp [structureMatrix]
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
end CMType
end OAT.Exponential
end
end
end

-- CurvePeriods.Frames.Algebraic
section
section
noncomputable section
namespace OAT.CurvePeriods.Frames
open Matrix Module Arith
open scoped Kronecker
public structure Framing (K n:Type) [Field K] [Fintype n] [DecidableEq n] where
  r:Matrix n n K
  unit:IsUnit r
  wt:n→ ℝ
namespace Framing
variable {K n:Type} [Field K] [Fintype n] [DecidableEq n]
  (F:Framing K n)
section
variable {L:Type} [Field L] [Algebra K L]
  (T:Matrix n n L)
public def matrix:Matrix n n L:= F.r.map (algebraMap K L) * T
public abbrev tests:Tests K L (n→ K) :=
  .ofMatrix K (F.matrix T) F.wt
lemma tests_apply (j:n) (x:n→ K) :
    (F.tests T).row j x = (F.matrix T *ᵥ fun j => algebraMap K L (x j)) j :=
  Tests.ofMatrix_apply ..
lemma matrix_unit (h:IsUnit T):IsUnit (F.matrix T) :=
  (F.unit.map (algebraMap K L).mapMatrix).mul h
lemma spans (h:IsUnit T):(F.tests T).Spans :=
  Tests.ofMatrix_spans K (linearIndependent_rows_of_isUnit (F.matrix_unit T h)) _
lemma unit_from_ext {R:Matrix n n K} (h:IsUnit (R.map (algebraMap K L))) :
    IsUnit R:= by
  simpa only [isUnit_iff_isUnit_det,← RingHom.mapMatrix_apply,
    ← RingHom.map_det,isUnit_map_iff] using h
lemma greedy {J:Type} [Finite J]
    (R:Matrix J n K) (w:J→ ℝ) :
    let A:= Tests.ofMatrix K (R.map (algebraMap K L) * T) w
    A.Spans →
    ∃ G:Framing K n,
      (∀ k:n,∃ j,G.wt k = w j ∧ (G.tests T).row k = A.row j) ∧
      ∀ j:J,A.row j ∈ (G.tests T).flag (w j):= by
  intro A h
  obtain ⟨r,hr⟩:= h.exists_optimal' (finrank_fintype_fun_eq_card K).symm
  let R':Matrix n n K:= R.submatrix r id
  have u:IsUnit (R'.map (algebraMap K L) * T):= by
    exact linearIndependent_rows_iff_isUnit.mp ((Tests.ofMatrix_li_iff K _ (w ∘ r)).mp hr.1.2)
  let G:Framing K n:= ⟨R',unit_from_ext (isUnit_of_mul_isUnit_left u),w ∘ r⟩
  exact ⟨G,fun k => ⟨r k,rfl,rfl⟩,hr.pulls⟩
end
variable {m:Type} [Fintype m] [DecidableEq m]
variable (m) in
public def copies:Framing K (n × m) where
  r:= F.r ⊗ₖ (1:Matrix m m K)
  unit:= Matrix.IsUnit.kronecker F.unit isUnit_one
  wt j:= F.wt j.1
public def IsRepeated (G:Framing K (n × m)):Prop :=
  ∃ H:Framing K n,G = H.copies m
variable [NumberField K] {S:Marks K} (i:RootI K)
public abbrev system (c:Comparison K n) (f:S→ Framing K n) :
    TestSystem S n where
  test v:= (f v).tests (c.here i v.val)ᵀ
  spans v:= (f v).spans _ ((isUnit_transpose _).mpr (c.unit_here i v.val))
public abbrev stages (c:Comparison K m) (f:S→ Framing K (n × m)) :
    TestSystem S (n × m) :=
  system i (Comparison.prod 1 c) f
lemma stages_test (c:Comparison K m) (f:S→ Framing K (n × m)) (v:S) :
    (stages i c f).test v =
      (f v).tests ((1:Matrix n n _) ⊗ₖ (c.here i v.val)ᵀ):= by
  change (f v).tests ((Comparison.prod 1 c).here i v.val)ᵀ = _
  rw [Comparison.here_prod,Comparison.here_one,← kroneckerMap_transpose,transpose_one]
end Framing
end OAT.CurvePeriods.Frames
end
end
noncomputable section
namespace OAT.CurvePeriods.Frames.Framing
open Matrix Module Arith
open scoped Kronecker
variable {K n m:Type} [Field K] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]
omit [DecidableEq m] in
lemma pulls_matrix {L:Type} [Field L] [Algebra K L]
    (A:Matrix n n L) (B:Matrix m m L) (a:n→ ℝ) (b:m→ ℝ)
    (R:Matrix m n K)
    (h:B * R.map (algebraMap K L) = R.map (algebraMap K L) * A)
    (w:∀ i j,b i ≠ a j→ R i j = 0) :
    (Tests.ofMatrix K A a).Pulls (Tests.ofMatrix K B b) R.toLin':= by
  intro i
  let f:= algebraMap K L
  have eq:((Tests.ofMatrix K B b).row i).comp R.toLin' =
      ∑ j,f (R i j) • (Tests.ofMatrix K A a).row j:= by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,toLin'_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
    refine (Tests.ofMatrix_apply (K:= K) B b i (R *ᵥ x)).trans ?_
    erw [funext (f.map_mulVec R x),mulVec_mulVec,h,← mulVec_mulVec]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun v => f (R i j) * v) (Tests.ofMatrix_apply (K:= K) A a j x).symm
  rw [eq]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  by_cases hij:b i = a j
  · exact Submodule.smul_mem _ _ (Tests.row_mem_flag_of_le hij.le)
  · rw [w i j hij,map_zero,zero_smul]
    exact Submodule.zero_mem _
variable [NumberField K] {l:Type} [Fintype l] [DecidableEq l]
  (b:Basis l ℚ K)
public def res:Matrix n n K →+* Matrix (n × l) (n × l) ℚ :=
  (compRingEquiv n l ℚ).toRingHom.comp (Exponential.dualAction b).mapMatrix
lemma res_apply (A:Matrix n n K) (i j:n × l) :
    res b A i j = Exponential.dualAction b (A i.1 j.1) i.2 j.2:= rfl
lemma res_transpose (A:Matrix n n K) :
    (res b A)ᵀ = res b.traceDual Aᵀ:= by
  ext
  rw [transpose_apply,res_apply,res_apply,transpose_apply,
    Exponential.dualAction_eq_leftMul_traceDual b]
  rfl
variable (n) in
public def lift:Matrix (n × l) n K :=
  of fun i j => if i.1 = j then b i.2 else 0
variable (n) in
public def proj:Matrix n (n × l) K :=
  (lift n b.traceDual)ᵀ
lemma res_lift (A:Matrix n n K) :
    (res b A).map (algebraMap ℚ K) * lift n b = lift n b * A:= by
  ext ⟨i,k⟩ j
  simp only [mul_apply,lift,of_apply,Fintype.sum_prod_type,map_apply,res_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Exponential.dualAction_apply,← Algebra.smul_def,b.sum_repr]
  rw [mul_comm]
lemma proj_res (A:Matrix n n K) :
    A * proj n b = proj n b * (res b A).map (algebraMap ℚ K):= by
  apply transpose_injective
  rw [transpose_mul,transpose_mul,proj,transpose_transpose,
    ← transpose_map,res_transpose,res_lift]
lemma proj_lift:proj n b * lift n b = 1:= by
  have h:∑ k,b.traceDual k * b k = 1:= by
    let x:K →+* ℂ:= Classical.ofNonempty
    apply x.injective
    simpa only [map_sum,map_mul,map_one,dotProduct,Function.comp_apply,ite_true]
      using Exponential.dotProduct_embeddings_traceDual b x x
  ext i j
  simp only [proj,lift,mul_apply,transpose_apply,of_apply,Fintype.sum_prod_type,
    ite_mul,zero_mul,mul_ite,mul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,h,one_apply]
  simp only [eq_comm]
section Local
variable {L:Type} [Field L] [CharZero L] [Algebra K L]
  (F:Framing K n) (T:Matrix n n L)
omit [CharZero L] in
lemma kron_lift :
    (T ⊗ₖ (1:Matrix l l L)) * (lift n b).map (algebraMap K L) =
      (lift n b).map (algebraMap K L) * T:= by
  ext ⟨i,k⟩ j
  simp only [lift,mul_apply,of_apply,map_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,one_apply,apply_ite (algebraMap K L),map_zero,
    mul_ite,ite_mul,mul_zero,zero_mul,mul_one,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [mul_comm]
omit [CharZero L] in
lemma proj_kron :
    T * (proj n b).map (algebraMap K L) =
      (proj n b).map (algebraMap K L) * (T ⊗ₖ (1:Matrix l l L)):= by
  apply transpose_injective
  rw [transpose_mul,transpose_mul,← transpose_map,proj,transpose_transpose,
    ← kroneckerMap_transpose,transpose_one,kron_lift]
public def enlarged:Matrix (n × l) (n × l) L :=
  (res b F.r).map (algebraMap ℚ L) * (T ⊗ₖ (1:Matrix l l L))
lemma enlarged_pulls :
    let A:= F.tests T
    let B:= Tests.ofMatrix K (enlarged b F T) (fun x => F.wt x.1)
    A.Pulls B (lift n b).toLin' ∧ B.Pulls A (proj n b).toLin':= by
  have e:(res b F.r).map (algebraMap ℚ L) =
      ((res b F.r).map (algebraMap ℚ K)).map (algebraMap K L):= by
    ext
    exact (map_ratCast (algebraMap K L) _).symm
  constructor
  · apply pulls_matrix
    · rw [matrix,enlarged,Matrix.mul_assoc,kron_lift,← Matrix.mul_assoc,e,
        ← Matrix.map_mul,res_lift,Matrix.map_mul,Matrix.mul_assoc]
    · intro i j h
      exact if_neg (ne_of_apply_ne F.wt h)
  · apply pulls_matrix
    · rw [matrix,enlarged,Matrix.mul_assoc,proj_kron,← Matrix.mul_assoc,e,
        ← Matrix.map_mul,proj_res,Matrix.map_mul,Matrix.mul_assoc]
    · intro i j h
      exact if_neg (ne_of_apply_ne F.wt h.symm)
end Local
section Commute
variable (T:Matrix m m ℂ)
lemma res_commute (F:Framing K n) :
    Commute ((res b (F.copies m).r).map (algebraMap ℚ ℂ)) (((1:Matrix n n ℂ) ⊗ₖ T ⊗ₖ (1:Matrix l l ℂ))):= by
  let R:= (res b (F.copies m).r).map (algebraMap ℚ ℂ)
  let R':= (res b F.r).map (algebraMap ℚ ℂ)
  have eq (i j:n) (x y:m) (a c:l) :
      R ((i,x),a) ((j,y),c) = if x = y then R' (i,a) (j,c) else 0:= by
    by_cases h:x = y <;>
      simp only [R,R',map_apply,res_apply,copies,kroneckerMap_apply,one_apply,h] <;>
      simp
  change R * (((1:Matrix n n ℂ) ⊗ₖ T ⊗ₖ (1:Matrix l l ℂ))) = (((1:Matrix n n ℂ) ⊗ₖ T ⊗ₖ (1:Matrix l l ℂ))) * R
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,c⟩
  simp only [mul_apply,Fintype.sum_prod_type,eq,kroneckerMap_apply,
    one_apply,mul_ite,ite_mul,zero_mul,mul_zero,one_mul,mul_one,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [mul_comm]
lemma enlarged_compat (F:Framing K (n × m)) (h:F.IsRepeated) :
    let R:= (res b F.r).map (algebraMap ℚ ℂ)
    RespectsWeight (fun i => F.wt i.1) (R * (((1:Matrix n n ℂ) ⊗ₖ T ⊗ₖ (1:Matrix l l ℂ))) * R⁻¹):= by
  obtain ⟨G,rfl⟩:= h
  intro R
  have h:IsUnit R :=
    ((G.copies m).unit.map (res b)).map (algebraMap ℚ ℂ).mapMatrix
  rw [(show Commute R (((1:Matrix n n ℂ) ⊗ₖ T ⊗ₖ (1:Matrix l l ℂ))) from res_commute b T G).eq,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv R (isUnit_iff_isUnit_det R |>.mp h),Matrix.mul_one]
  intro i j ne
  rw [kroneckerMap_apply,kroneckerMap_apply,one_apply_ne (ne_of_apply_ne G.wt ne),
    zero_mul,zero_mul]
end Commute
variable {S:Marks K} (i:RootI K)
include b in
lemma cvg_with [GeometryResults] {A:CmpFamily K} (hA:A.Converges i S)
    (c:Comparison K m) (hc:A.mem c)
    (f:S→ Framing K (n × m)) (hf:∀ p:S.finite,(f (S.fin p)).IsRepeated) :
    (stages i c f).Converges:= by
  let c₁:= (1:Comparison K n).prod c
  let c₂:= c₁.prod (1:Comparison K l)
  let B:Betti S c₂ :=
    { r:= fun v => res b (f v).r
      unit:= fun v => (f v).unit.map (res b)
      wt:= fun v j => (f v).wt j.1
      compat:= by
        intro p v
        simp only [c₂,c₁,Comparison.mat_prod,Comparison.mat_one,
          ← kroneckerMap_transpose,transpose_one]
        exact enlarged_compat b _ _ (hf p) }
  have cv:= hA _ c₂ (A.prod (A.prod A.one hc) A.one) B
  let T (v:S):= (c₁.here i v.val)ᵀ
  have test (v:S):(B.system i).toTest.test v =
      Tests.ofMatrix K (enlarged b (f v) (T v)) (fun j => (f v).wt j.1):= by
    change Tests.ofMatrix K (B.test i v) (B.wt v) = _
    rw [Betti.test_eq]
    unfold c₂
    rw [Comparison.here_prod,Comparison.here_one,← kroneckerMap_transpose,transpose_one]
    rfl
  refine GeometryResults.retract cv (lift _ b).toLin' (proj _ b).toLin' ?_ ?_ ?_
  · rw [← Matrix.toLin'_mul,proj_lift,Matrix.toLin'_one]
  · intro v; rw [test]; exact (enlarged_pulls b (f v) (T v)).1
  · intro v; rw [test]; exact (enlarged_pulls b (f v) (T v)).2
theorem stages_converge [GeometryResults] {A:CmpFamily K} (hA:A.Converges i S)
    (c:Comparison K m) (hc:A.mem c)
    (f:S→ Framing K (n × m)) (hf:∀ p:S.finite,(f (S.fin p)).IsRepeated) :
    (stages i c f).Converges :=
  cvg_with (finBasis ℚ K) i hA c hc f hf
end OAT.CurvePeriods.Frames.Framing
section
namespace OAT.CurvePeriods.Frames
open Matrix Module Arith MvPolynomial
variable {K d σ:Type} [Field K]
  [Fintype d] [DecidableEq d]
  [Fintype σ] [DecidableEq σ]
section
variable {L:Type} [Field L] [Algebra K L]
public structure Encoding (x:σ→ K) (T:Matrix σ σ L)
    (B:Matrix d d L) (w:d→ ℝ) where
  unit:IsUnit T
  unitB:IsUnit B
  m:ℝ
  low (i):m ≤ w i
  P:d→ d→ MvPolynomial σ K
  δ:ℕ
  deg (i j):(P i j).totalDegree ≤ δ
  s:L
  ne:s ≠ 0
  eval (i j):aeval (T *ᵥ (algebraMap K L ∘ x)) (P i j) = s * B i j
public def Encoding.Plain {x:σ→ K} {T:Matrix σ σ L} {B:Matrix d d L} {w}
    (e:Encoding x T B w):Prop :=
  T = 1 ∧ e.δ = 0 ∧
    ∃ R:Matrix d d K,R.map (algebraMap K L) = B ∧ ∀ i j,e.P i j = C (R i j)
open IntermediateField
omit [Fintype σ] [DecidableEq σ] in
open scoped algebraAdjoinAdjoin in
lemma clear_encoding {ι:Type} [Finite ι] (z:σ→ L) (v:ι→ L)
    (h:∀ i,v i ∈ adjoin K (Set.range z)) :
    ∃ s:L,s ≠ 0 ∧ ∀ i,∃ p:MvPolynomial σ K,aeval z p = s * v i:= by
  let R:= Algebra.adjoin K (Set.range z)
  let E:= adjoin K (Set.range z)
  obtain ⟨⟨b,hb⟩,vb⟩:= IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun i => (⟨v i,h i⟩:E))
  refine ⟨b.val,fun h0 => nonZeroDivisors.ne_zero hb (Subtype.ext h0),?_⟩
  intro i
  obtain ⟨g,hg⟩:= vb i
  have mem:b.val * v i ∈ Algebra.adjoin K (Set.range z):= by
    have eq:g.val = b.val * v i:= congrArg Subtype.val hg
    rw [← eq]
    exact g.property
  rwa [Algebra.adjoin_range_eq_range_aeval] at mem
variable {T:Matrix σ σ L} {B:Matrix d d L}
lemma encode (x:σ→ K) (t:IsUnit T) (b:IsUnit B) (w:d→ ℝ)
    (h:∀ i j,B i j ∈ adjoin K (Set.range (T *ᵥ (algebraMap K L ∘ x)))) :
    Nonempty (Encoding x T B w):= by
  obtain ⟨m,hm⟩:= Finite.exists_ge w
  obtain ⟨s,ns,h⟩:= clear_encoding _ (fun z:d × d => B z.1 z.2) (fun _ => h _ _)
  choose P eq using h
  obtain ⟨δ,deg⟩:= Finite.exists_le (fun k => (P k).totalDegree)
  exact ⟨t,b,m,hm,fun i j => P (i,j),δ,fun i j => deg (i,j),s,ns,fun i j => eq (i,j)⟩
lemma encode_plain (x:σ→ K) (t:T = 1) (b:IsUnit B) (w:d→ ℝ)
    (h:∀ i j,B i j ∈ (⊥:IntermediateField K L)) :
    ∃ e:Encoding x T B w,e.Plain:= by
  obtain ⟨m,hm⟩:= Finite.exists_ge w
  choose r hr using fun i j => mem_bot.mp (h i j)
  subst T
  exact ⟨⟨isUnit_one,b,m,hm,fun i j => C (r i j),0,by simp,
    1,one_ne_zero,by simp [hr]⟩,rfl,rfl,of r,Matrix.ext hr,fun _ _ => rfl⟩
end
variable [NumberField K]
public structure Center (_i:RootI K) (A:CmpFamily K) where
  shape:Type
  [ft:Fintype shape]
  [dec:DecidableEq shape]
  c:Comparison K shape
  mem:A.mem c
  x:shape→ K
public instance {j:RootI K} {F:CmpFamily K} (c:Center j F):Fintype c.shape:= c.ft
public instance {j:RootI K} {F:CmpFamily K} (c:Center j F):DecidableEq c.shape:= c.dec
variable {A:CmpFamily K} {i:RootI K}
namespace Center
public instance:Nonempty (Center i A) :=
  ⟨Unit,1,A.one,0⟩
open IntermediateField Filter
variable (p q:Center i A)
public def z (v:Place K):p.shape→ v.Completion :=
  (p.c.here i v)ᵀ *ᵥ (algebraMap K _ ∘ p.x)
public def fld (v:Place K):IntermediateField K v.Completion :=
  adjoin K (Set.range (p.z v))
public instance:Preorder (Center i A) :=
  Preorder.lift fld
public def add:Center i A :=
  ⟨p.shape ⊕ q.shape,p.c.sum q.c,A.sum p.mem q.mem,Sum.elim p.x q.x⟩
lemma z_add (v:Place K) :
    (p.add q).z v = Sum.elim (p.z v) (q.z v):= by
  change ((p.c.sum q.c).here i v)ᵀ *ᵥ (algebraMap K _ ∘ Sum.elim p.x q.x) =
    (Sum.elim (p.z v) (q.z v):p.shape ⊕ q.shape→ _)
  simp only [Comparison.here_sum,fromBlocks_transpose,transpose_zero,
    fromBlocks_mulVec,zero_mulVec,add_zero,zero_add]
  rfl
public instance:IsDirectedOrder (Center i A):= by
  constructor
  intro p q
  refine ⟨p.add q,fun v => adjoin.mono _ _ _ ?_,fun v => adjoin.mono _ _ _ ?_⟩
  · rintro _ ⟨j,rfl⟩
    rw [z_add]
    exact ⟨Sum.inl j,rfl⟩
  · rintro _ ⟨j,rfl⟩
    rw [z_add]
    exact ⟨Sum.inr j,rfl⟩
lemma eventually_mem {v:Place K} {a} (ha:a ∈ A.field i v) :
    ∀ᶠ p:Center i A in atTop,a ∈ p.fld v:= by
  classical
  induction ha using IntermediateField.adjoin_induction with
  | algebraMap => exact Eventually.of_forall (fun _ => _root_.algebraMap_mem _ _)
  | add _ _ _ _ h k => exact h.mp (k.mono fun _ hk hh => add_mem hh hk)
  | mul _ _ _ _ h k => exact h.mp (k.mono fun _ hk hh => mul_mem hh hk)
  | inv _ _ h => exact h.mono fun _ hh => inv_mem hh
  | mem _ h =>
    obtain ⟨n,_,c,hc,j,k,rfl⟩:= h
    let r:Center i A:= ⟨n,c,hc,Pi.single j 1⟩
    filter_upwards [eventually_ge_atTop r] with p hp
    refine hp v (subset_adjoin _ _ ⟨k,?_⟩)
    change ((c.here i v)ᵀ *ᵥ (algebraMap K _ ∘ Pi.single j 1)) k = _
    rw [show algebraMap K v.Completion ∘ Pi.single j 1 = Pi.single j 1 by
      funext t; simp [Pi.single_apply,apply_ite (algebraMap _ _)],mulVec_single_one]
    rfl
end Center
open Filter
theorem exists_encodings {S:Marks K} (B:BasisSystem S d)
    (h:B.toTest.DefinedOver (A.coeff i S)) :
    ∃ (p:Center i A) (e:∀ v:S,
      Encoding p.x (p.c.here i v.val)ᵀ (B.matrix v) (B.wt v)),
      ∀ t,(e (S.fin t)).Plain:= by
  have entry (v:S):∀ j k,B.matrix v j k ∈ A.field i v.val :=
    (Tests.ofMatrix_definedOver _ (B.wt v)).mp (h v)
  have ev:∀ᶠ p:Center i A in atTop,∀ (v:S) j k,
      B.matrix v j k ∈ p.fld v.val:= by
    simp only [eventually_all]
    exact fun v j k => Center.eventually_mem (entry v j k)
  obtain ⟨p,hp⟩:= ev.exists
  have enc (v:S):∃ e:Encoding p.x (p.c.here i v.val)ᵀ (B.matrix v) (B.wt v),
      ¬v.val.IsInf→ e.Plain:= by
    induction v using S.elim with
    | arch v =>
      obtain ⟨e⟩:= encode p.x ((isUnit_transpose _).mpr (p.c.unit_here i _))
        (B.unit (S.inf v)) (B.wt (S.inf v)) (hp (S.inf v))
      exact ⟨e,fun hv => (hv (Place.isInf_inf v)).elim⟩
    | nonarch t =>
      have ef:A.field i (S.fin t).val = ⊥:= A.field_fin i _
      have ent:= entry (S.fin t)
      rw [ef] at ent
      have one:(p.c.here i (S.fin t).val)ᵀ = 1:= by
        rw [Marks.fin_val,Comparison.here_fin,transpose_one]
      obtain ⟨e,he⟩:= encode_plain p.x one (B.unit _) (B.wt (S.fin t)) ent
      exact ⟨e,fun _ => he⟩
  choose e he using enc
  exact ⟨p,e,fun t => he (S.fin t) (Place.not_isInf_fin t.val)⟩
end OAT.CurvePeriods.Frames
end
end
end

-- CurvePeriods.Frames.FlagEstimate
section
section
noncomputable section
namespace OAT.CurvePeriods.Frames
open Module Submodule
variable {K P:Type} [Field K] [AddCommGroup P] [Module K P]
section Flag
private lemma layer_bound
    {L H W:Submodule K P} [FiniteDimensional K H] [FiniteDimensional K W]
    (hLH:L ≤ H) (f:Submodule K P→ ℝ) {C:ℝ} (hC:0 ≤ C)
    (all:∀ T p,f T ≤ f (T ⊔ K ∙ p) + C)
    (good:∀ T,L ≤ T→ ∀ p ∈ H,p ∈ W→ f T ≤ f (T ⊔ K ∙ p)) :
    f L + C * finrank K ↥(L ⊔ W) ≤ f H + C * finrank K ↥(H ⊔ W):= by
  suffices ∀ T:Submodule K P,L ≤ T→ T ≤ H →
      f T + C * finrank K ↥(T ⊔ W) ≤ f H + C * finrank K ↥(H ⊔ W) from
    this _ le_rfl hLH
  intro T
  induction T using
      (measure fun T:Submodule K P => finrank K H - finrank K T).wf.induction with
  | h T ih =>
    intro hLT hTH
    rcases hTH.eq_or_lt with rfl | lt
    · exact le_rfl
    obtain ⟨p,hp,hpt,hgood⟩:∃ p ∈ H,p ∉ T ∧ (p ∈ W ∨ p ∉ T ⊔ W):= by
      obtain ⟨x,hx,hxt⟩:= SetLike.not_le_iff_exists.mp lt.not_ge
      by_cases h:x ∈ T ⊔ W
      · obtain ⟨y,hy,p,hp,rfl⟩:= mem_sup.mp h
        exact ⟨p,(H.add_mem_iff_right (hTH hy)).mp hx,fun e => hxt (T.add_mem hy e),.inl hp⟩
      · exact ⟨_,hx,hxt,.inr h⟩
    let U:= T ⊔ K ∙ p
    have hpU:p ∈ U:= mem_sup_right (mem_span_singleton_self p)
    have hTU:T < U:= lt_of_le_not_ge le_sup_left (fun e => hpt (e hpU))
    have hUH:U ≤ H:= sup_le hTH ((span_singleton_le_iff_mem _ _).mpr hp)
    have:= finiteDimensional_of_le hUH
    have hdec:finrank K H - finrank K U < finrank K H - finrank K T:= by
      have:= finrank_lt_finrank_of_lt hTU
      have:= finrank_mono hUH
      omega
    apply le_trans _ (ih U hdec (hLT.trans hTU.le) hUH)
    have mono:T ⊔ W ≤ U ⊔ W:= sup_le_sup_right hTU.le _
    rcases hgood with good' | bad
    · exact add_le_add (good T hLT p hp good')
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (finrank_mono mono)) hC)
    · have strict:T ⊔ W < U ⊔ W :=
        lt_of_le_not_ge mono (fun e => bad (e (mem_sup_left hpU)))
      have hr:(finrank K ↥(T ⊔ W):ℝ) + 1 ≤ finrank K ↥(U ⊔ W):= by
        exact_mod_cast finrank_lt_finrank_of_lt strict
      linarith only [show f T ≤ f U + C from all T p,mul_le_mul_of_nonneg_left hr hC]
end Flag
section Moments
variable {X Y:Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  (E:P →ₗ[K] X →ₗ[K] Y)
public def blind (U:Submodule K X):Submodule K P :=
  LinearMap.ker (LinearMap.lcomp K Y U.subtype ∘ₗ E)
lemma mem_blind {U:Submodule K X} {p:P} :
    p ∈ blind E U ↔ ∀ x ∈ U,E p x = 0:= by
  refine LinearMap.mem_ker.trans ⟨?_,?_⟩
  · exact fun h x hx => DFunLike.congr_fun h ⟨x,hx⟩
  · exact fun h => LinearMap.ext fun x => h x.val x.property
public def shut (U:Submodule K X) (V:Submodule K P):Submodule K X :=
  U ⊓ blind E.flip V
lemma mem_shut {U:Submodule K X} {V:Submodule K P} {x:X} :
    x ∈ shut E U V ↔ x ∈ U ∧ ∀ p ∈ V,E p x = 0 :=
  mem_inf.trans (and_congr_right fun _ => mem_blind _)
lemma shut_eq_self {U:Submodule K X} {V:Submodule K P}
    (h:V ≤ blind E U):shut E U V = U :=
  le_antisymm inf_le_left fun _ hx =>
    (mem_shut _).mpr ⟨hx,fun _ hp => (mem_blind _).mp (h hp) _ hx⟩
lemma shut_sup_span (U:Submodule K X) (V:Submodule K P) (p:P) :
    shut E U (V ⊔ K ∙ p) = shut E U V ⊓ (E p).ker:= by
  ext x
  rw [mem_shut,mem_inf,mem_shut,and_assoc]
  change _ ∧ V ⊔ K ∙ p ≤ (E.flip x).ker ↔ _
  rw [sup_le_iff,span_singleton_le_iff_mem]
  rfl
lemma finrank_shut [FiniteDimensional K X] [FiniteDimensional K Y]
    (U:Submodule K X) (V:Submodule K P) [FiniteDimensional K V] :
    (finrank K V:ℝ) - finrank K ↥(V ⊓ blind E U) ≤
      (finrank K U - (finrank K (shut E U V):ℝ)) * finrank K Y:= by
  let M:= shut E U V
  have sub:M ≤ U:= inf_le_left
  let res:(U →ₗ[K] Y) →ₗ[K] M →ₗ[K] Y :=
    LinearMap.lcomp K Y (inclusion sub)
  have onto:res.range = ⊤:= by
    obtain ⟨g,hg⟩:= LinearMap.exists_leftInverse_of_injective (inclusion sub)
      (LinearMap.ker_eq_bot.mpr (inclusion_injective sub))
    refine LinearMap.range_eq_top.mpr fun f => ⟨f ∘ₗ g,?_⟩
    change (_ ∘ₗ _) ∘ₗ _ = _
    rw [LinearMap.comp_assoc,hg,LinearMap.comp_id]
  let R:= LinearMap.lcomp K Y U.subtype ∘ₗ E
  have h:V.map R ≤ res.ker:= by
    rintro _ ⟨p,hp,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun x =>
      ((mem_shut E).mp x.property).2 p hp)
  have hr:= res.finrank_range_add_finrank_ker
  rw [onto,finrank_top,finrank_linearMap,finrank_linearMap] at hr
  rw [← R.finrank_map_add_finrank_inf_ker V,show R.ker = blind E U from rfl,
      Nat.cast_add,add_sub_cancel_right,sub_mul,le_sub_iff_add_le',← Nat.cast_mul,
      ← Nat.cast_mul,← hr,Nat.cast_add]
  exact (add_le_add le_rfl (Nat.cast_le.mpr (finrank_mono h)))
end Moments
section Cost
variable [NumberField K] {S:Marks K}
  {n d:Type} [Fintype n] [Fintype d]
  (A:TestSystem S n) (B:TestSystem S d)
  (H:Submodule K (n→ K))
  (e:(n→ K) →ₗ[K] (d→ K))
omit [Fintype d] in
private lemma good_step {a:ℝ}
    (semi:∀ T:Submodule K (d→ K),a * finrank K T ≤ B.cost T)
    (good:∀ v,((A.test v).restrict H).Pulls (B.test v) (e ∘ₗ H.subtype)) :
    score A.cost a H ≤ score A.cost a (H ⊓ e.ker):= by
  have hc:= TestSystem.cost_flag (A:= A) (B:= B) good
  rw [LinearMap.ker_comp,map_comap_eq,LinearMap.range_comp,range_subtype] at hc
  unfold score
  rw [← e.finrank_map_add_finrank_inf_ker H,Nat.cast_add,mul_add]
  linarith only [hc,semi (H.map e)]
public def loss (d:Type) [Fintype d] (a:ℝ) (m:S→ ℝ):ℝ :=
  |a - ∑ v:S,v.val.weight * m v| * Fintype.card d
lemma loss_nonneg (d:Type) [Fintype d] (a:ℝ) (m:S→ ℝ) :
    0 ≤ loss d a m:= by
  unfold loss; positivity
private lemma any_step (a:ℝ) {m:S→ ℝ} (low:∀ v j,m v ≤ (A.test v).wt j) :
    score A.cost a H ≤ score A.cost a (H ⊓ e.ker) + loss d a m:= by
  let z:= ∑ v:S,v.val.weight * m v
  have hc:= TestSystem.cost_le_diff low (inf_le_left (a:= H) (b:= e.ker))
  have hd:(a - z) * finrank K (H.map e) ≤ loss d a m:= by
    refine mul_le_mul (le_abs_self _) ?_ (Nat.cast_nonneg _) (abs_nonneg _)
    exact Nat.cast_le.mpr ((H.map e).finrank_le.trans
      (finrank_fintype_fun_eq_card K).le)
  have hr:((finrank K (H.map e)):ℝ) = finrank K H - (finrank K ↥(H ⊓ e.ker):ℝ):= by
    rw [eq_sub_iff_add_eq,← Nat.cast_add,e.finrank_map_add_finrank_inf_ker]
  unfold score
  rw [hr,sub_mul] at hd
  linarith only [hc,hd]
lemma flag_estimate
    {U:Submodule K (n→ K)} {a s:ℝ} (hsa:s ≤ a)
    (hull:IsLargest A.cost s U)
    (semi:∀ T:Submodule K (d→ K),a * finrank K T ≤ B.cost T)
    {m:S→ ℝ} (low:∀ v j,m v ≤ (A.test v).wt j)
    (E:P →ₗ[K] (n→ K) →ₗ[K] d→ K)
    (V W:Submodule K P) [FiniteDimensional K V] (sub:W ≤ V)
    (F:ℕ→ Submodule K P) (anti:Antitone F)
    {N:ℕ} (start:F 0 = V) (last:F N = V ⊓ blind E U)
    (good:∀ i,∀ p ∈ F i,p ∈ W →
      ∀ H:Submodule K (n→ K),F (i+1) ≤ blind E H →
      ∀ v,((A.test v).restrict H).Pulls (B.test v) (E p ∘ₗ H.subtype)) :
    (a - s) * (finrank K V - (finrank K ↥(V ⊓ blind E U):ℝ)) ≤
      (loss d a m * Fintype.card d) *
      (finrank K V - (finrank K ↥((V ⊓ blind E U) ⊔ W):ℝ)):= by
  let f T:= score A.cost a (shut E U T)
  let C:= loss d a m
  have C0:0 ≤ C:= loss_nonneg ..
  have:= finiteDimensional_of_le sub
  have ff:Antitone (fun i => f (F i) + C * finrank K ↥(F i ⊔ W)):= by
    apply antitone_nat_of_succ_le
    intro i
    have:= finiteDimensional_of_le ((anti (Nat.zero_le i)).trans start.le)
    apply layer_bound (anti i.le_succ) f C0
    · intro T p
      dsimp only [f]
      rw [shut_sup_span]
      exact any_step A _ _ a low
    · intro T sub' p hp hpw
      dsimp only [f]
      rw [shut_sup_span]
      apply good_step A B _ _ semi
      exact good i p hp hpw _ (fun q hq => (mem_blind _).mpr
        (fun x hx => ((mem_shut _).mp hx).2 q (sub' hq)))
  have est:= ff (Nat.zero_le N)
  dsimp only [f] at est
  rw [start,sup_eq_left.mpr sub,last,shut_eq_self _ inf_le_right] at est
  have max:= hull.le (shut E U V)
  have core :
      (a - s) * (finrank K U - (finrank K (shut E U V):ℝ)) ≤
      C * (finrank K V - (finrank K ↥((V ⊓ blind E U) ⊔ W):ℝ)):= by
    unfold score at est max
    linarith only [est,max]
  refine (mul_le_mul_of_nonneg_left (finrank_shut E U V)
    (sub_nonneg.mpr hsa)).trans ?_
  rw [finrank_fintype_fun_eq_card,← mul_assoc,mul_right_comm (loss d a m)]
  exact mul_le_mul_of_nonneg_right core (Nat.cast_nonneg _)
end Cost
end OAT.CurvePeriods.Frames
end
end
end

-- CurvePeriods.Frames.Boundary
section
section
noncomputable section
namespace OAT.CurvePeriods.Frames
open MvPolynomial Submodule Module
private lemma exists_component_flag {R:Type*} [CommRing R] [IsNoetherianRing R]
    {J m:Ideal R} [hm:m.IsPrime] (h:J ≤ m) :
    ∃ (t:R) (G:ℕ→ Ideal R),colon J {t} ≠ ⊤ ∧
      Antitone G ∧ G 0 = ⊤ ∧ ⨅ i,G i = colon J {t} ∧
      ∀ i,∀ x ∈ G i,∀ y ∈ m,x * y ∈ G (i + 1):= by
  obtain ⟨p,hp,hpm⟩:= Ideal.exists_minimalPrimes_le h
  have prime:= hp.isPrime
  obtain ⟨t,ht⟩:= exists_eq_colon_of_mem_minimalPrimes (x:= 1) (N:= J) (I:= p) (by
    simpa [show colon J {1} = J by ext; simp [mem_colon_singleton]] using hp)
  let π:= Ideal.Quotient.mk p
  have ker:Ideal.comap π ⊥ = p:= Ideal.mk_ker
  have m':m.map π ≠ ⊤:= fun e => hm.ne_top (by
    rw [← sup_eq_left.mpr hpm,← ker,← Ideal.comap_map_of_surjective π
      Ideal.Quotient.mk_surjective,e]
    rfl)
  refine ⟨t,fun i => Ideal.comap π (m.map π ^ i),ht ▸ prime.ne_top,?_,?_,?_,?_⟩
  · exact fun _ _ e => Ideal.comap_mono (Ideal.pow_le_pow_right e)
  · simp
  · rw [← Ideal.comap_iInf,Ideal.iInf_pow_eq_bot_of_isDomain _ m',ker,ht]
  · intro i x hx y hy
    rw [Ideal.mem_comap,map_mul,pow_succ]
    exact Ideal.mul_mem_mul hx (Ideal.mem_map_of_mem π hy)
open Filter
lemma exists_slow_step {g:ℕ→ ℝ} (pos:∀ n,0 < g n)
    {d:ℕ} (bound:∀ n,g n ≤ ((n:ℝ) + 1) ^ d)
    {C δ:ℝ} (hC:0 ≤ C) (hδ:0 < δ) (b:ℕ) :
    ∃ n,C * (g (n + b) - g n) < δ * g (n + b):= by
  by_contra! fast
  let r:= 1 + δ / (C+1)
  have hr:1 < r:= (lt_add_iff_pos_right _).mpr (by positivity)
  have hr0:0 < r:= one_pos.trans hr
  have step (n):r * g n ≤ g (n + b):= by
    have hp:= mul_pos hδ (pos (n+b))
    have mono:0 ≤ g (n+b) - g n:= by
      by_contra! h
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC h.le)
        (hp.trans_le (fast n))
    dsimp only [r]
    rw [add_mul,one_mul,← le_sub_iff_add_le',div_mul_eq_mul_div,
      div_le_iff₀' (by positivity)]
    exact ((mul_le_mul_of_nonneg_left (sub_nonneg.mp mono) hδ.le).trans (fast n)).trans
      (mul_le_mul_of_nonneg_right (by simp) mono)
  have lower (n:ℕ):r ^ n * g 0 ≤ g (n*b):= by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (step _)
  have t:= (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul (((b:ℝ)+1)^d)
  rw [mul_zero] at t
  obtain ⟨n,hn,hn'⟩ :=
    ((t.eventually (gt_mem_nhds (pos 0))).and (eventually_ge_atTop 1)).exists
  apply hn.not_ge
  rw [← mul_div_assoc,← mul_pow,le_div_iff₀' (pow_pos hr0 _)]
  refine ((lower n).trans (bound _)).trans (pow_le_pow_left₀ (by positivity) ?_ d)
  rw [Nat.cast_mul,mul_comm (_+1),mul_add,mul_one]
  exact add_le_add le_rfl (by exact_mod_cast hn')
variable {σ K:Type} [Field K]
public abbrev piece (σ K:Type) [Field K] (n:ℕ) :=
  restrictTotalDegree σ K n
lemma mem_piece {n:ℕ} {p:MvPolynomial σ K} :
    p ∈ piece σ K n ↔ p.totalDegree ≤ n :=
  mem_restrictTotalDegree ..
lemma piece_mono:Monotone (piece σ K) :=
  fun _ _ h _ hp => mem_piece.mpr ((mem_piece.mp hp).trans h)
variable [Finite σ]
open PolyAction in
private lemma small_boundary {I:Submodule K (MvPolynomial σ K)} (hi:1 ∉ I)
    {C δ:ℝ} (hC:0 ≤ C) (hδ:0 < δ) (b:ℕ) :
    ∃ n,
      let W:= piece σ K n
      let V:= piece σ K (n+b)
      C * (finrank K V - (finrank K ↥((V ⊓ I) ⊔ W):ℝ)) <
        δ * (finrank K V - (finrank K ↥(V ⊓ I):ℝ)):= by
  let g (n:ℕ):ℝ:= finrank K (piece σ K n) - (finrank K ↥(piece σ K n ⊓ I):ℝ)
  have pos n:0 < g n:= by
    refine sub_pos.mpr (Nat.cast_lt.mpr (finrank_lt_finrank_of_lt
      (lt_of_le_not_ge inf_le_left ?_)))
    exact fun h => hi ((h (show 1 ∈ piece σ K n by simp [mem_piece])).2)
  let:= Fintype.ofFinite σ
  have bound n:g n ≤ ((n:ℝ) + 1) ^ Fintype.card σ:= by
    refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
    norm_cast
    have h:Function.Injective ⇑(coeffVec n ∘ₗ (piece σ K n).subtype) :=
      fun p q e => Subtype.ext
        (coeffVec_ext (mem_piece.mp p.property) (mem_piece.mp q.property) e)
    exact (LinearMap.finrank_le_finrank_of_injective h).trans
      ((finrank_fintype_fun_eq_card K).le.trans (Mon.card_le σ n))
  obtain ⟨n,hn⟩:= exists_slow_step pos bound hC hδ b
  refine ⟨n,?_⟩
  intro W V
  have sub:W ≤ V:= piece_mono (Nat.le_add_right _ _)
  have:= finiteDimensional_of_le (show V ⊓ I ≤ V from inf_le_left)
  have hr:= congrArg (Nat.cast:ℕ→ ℝ) (finrank_sup_add_finrank_inf_eq (V ⊓ I) W)
  rw [inf_right_comm,inf_eq_right.mpr sub,Nat.cast_add,Nat.cast_add] at hr
  rw [show (finrank K V - (finrank K ↥((V ⊓ I) ⊔ W):ℝ)) = g (n+b) - g n by
    dsimp only [g]; linarith only [hr]]
  exact hn
lemma boundary_data (b:ℕ) (x:σ→ K)
    (J:Ideal (MvPolynomial σ K)) (h:J ≤ RingHom.ker (eval x))
    {C δ:ℝ} (hC:0 ≤ C) (hδ:0 < δ) :
    ∃ (t:MvPolynomial σ K) (n:ℕ) (F:ℕ→ Submodule K (MvPolynomial σ K)) (N:ℕ),
      let W:= piece σ K n
      let V:= piece σ K (n+b)
      let T:= V ⊓ (colon J {t}).restrictScalars K
      Antitone F ∧ F 0 = V ∧ F N = T ∧
      (∀ i,∀ p ∈ F i,p ∈ W→ ∀ q ∈ piece σ K b,eval x q = 0 →
        p * q ∈ F (i+1)) ∧
      C * (finrank K V - (finrank K ↥(T ⊔ W):ℝ)) <
        δ * (finrank K V - (finrank K T:ℝ)):= by
  have:= RingHom.ker_isPrime (eval x)
  obtain ⟨t,G,ne,anti,start,last,mul⟩:= exists_component_flag h
  obtain ⟨n,hn⟩:= small_boundary (I:= (colon J {t}).restrictScalars K)
    (fun e => ne ((Ideal.eq_top_iff_one _).mpr e)) hC hδ b
  let V:= piece σ K (n+b)
  let F (i:ℕ):= V ⊓ (G i).restrictScalars K
  have anti':Antitone F:= fun _ _ le => inf_le_inf le_rfl (anti le)
  obtain ⟨N,_,min⟩:= (measure fun i => finrank K (F i)).wf.has_min _ Set.univ_nonempty
  have:= finiteDimensional_of_le (show F N ≤ V from inf_le_left)
  have bottom (i):F N ≤ F i:= by
    rcases le_total i N with a|a
    · exact anti' a
    · by_contra hnle
      exact min i trivial (finrank_lt_finrank_of_lt (lt_of_le_not_ge (anti' a) hnle))
  refine ⟨t,n,F,N,anti',?_,?_,?_,hn⟩
  · simp [F,start,V]
  · rw [← last]
    refine le_antisymm ?_ (inf_le_inf le_rfl (iInf_le G N))
    intro p hp
    exact ⟨hp.1,Ideal.mem_iInf.mpr fun i => (bottom i hp).2⟩
  · intro i p hp hpw q hq e
    exact ⟨mem_piece.mpr ((totalDegree_mul p q).trans
      (Nat.add_le_add (mem_piece.mp hpw) (mem_piece.mp hq))),mul i p hp.2 q e⟩
end OAT.CurvePeriods.Frames
end
end
end

-- CurvePeriods.Frames.Tower
section
section
noncomputable section
namespace OAT.CurvePeriods.Frames
open MvPolynomial Submodule
variable {K:Type} [Field K] [NumberField K]
  {S:Marks K} {d:Type}
public structure Tower (σ:Type) (B:TestSystem S d) where
  center:σ→ K
  b:ℕ
  shape:ℕ→ Type
  [ft:∀ D,Fintype (shape D)]
  m:S→ ℝ
  stage (D:ℕ):TestSystem S (shape D)
  low (D) (v) (j):m v ≤ ((stage D).test v).wt j
  cvg (D):(stage D).Converges
  moment (D):(MvPolynomial σ K) →ₗ[K] (shape D→ K) →ₗ[K] d→ K
  lift (D):(d→ K) →ₗ[K] (shape D→ K)
  pulls (D):B.Pulls (stage D) (lift D)
  at_lift (D) (p) (x) (deg:p.totalDegree ≤ D) :
    moment D p (lift D x) = eval center p • x
  transition (D D') (r:MvPolynomial σ K) (deg:D + r.totalDegree ≤ D') :
    ∃ f,(stage D').Pulls (stage D) f ∧
      ∀ p:MvPolynomial σ K,p.totalDegree ≤ D →
        ∀ x,moment D' (p * r) x = moment D p (f x)
  filtered (D) (H:Submodule K (shape D→ K)) (p:MvPolynomial σ K) :
    p.totalDegree ≤ D →
    (∀ q:MvPolynomial σ K,q.totalDegree ≤ b→ eval center q = 0 →
      ∀ x ∈ H,moment D (p * q) x = 0) →
    ∀ v,(((stage D).test v).restrict H).Pulls (B.test v) (moment D p ∘ₗ H.subtype)
public instance {σ:Type} {B:TestSystem S d} (t:Tower σ B) (D:ℕ):Fintype (t.shape D):= t.ft D
variable {σ:Type} {B:TestSystem S d}
namespace Tower
public structure Hulls (T:Tower σ B) (s:ℝ) where
  U (D):Submodule K (T.shape D→ K)
  largest (D):IsLargest (T.stage D).cost s (U D)
  natural {D D' f} :
    (T.stage D').Pulls (T.stage D) f→ ∀ x ∈ U D',f x ∈ U D
  central (D):∃ y,y ≠ 0 ∧ T.lift D y ∈ U D
namespace Hulls
variable {T:Tower σ B} {s:ℝ} (H:T.Hulls s)
public def rel (D:ℕ):Submodule K (MvPolynomial σ K) :=
  piece σ K D ⊓ blind (T.moment D) (H.U D)
lemma rel_mul {D D':ℕ} {p:MvPolynomial σ K}
    (h:p ∈ H.rel D) (r:MvPolynomial σ K)
    (deg:D + r.totalDegree ≤ D') :
    p * r ∈ H.rel D':= by
  have hp:= mem_piece.mp h.1
  refine ⟨mem_piece.mpr ((totalDegree_mul p r).trans
    ((Nat.add_le_add_right hp _).trans deg)),(mem_blind _).mpr ?_⟩
  obtain ⟨f,hf,he⟩:= T.transition D D' r deg
  intro x hx
  rw [he p hp]
  exact (mem_blind _).mp h.2 _ (H.natural hf x hx)
lemma rel_mono:Monotone H.rel:= by
  intro D D' le p h
  simpa using H.rel_mul (D':= D') h 1 (by simpa)
public def ideal:Ideal (MvPolynomial σ K) where
  __:= (iSup H.rel).toAddSubmonoid
  smul_mem' r p hp:= by
    obtain ⟨D,h⟩:= (mem_iSup_of_directed H.rel H.rel_mono.directed_le).mp hp
    rw [smul_eq_mul,mul_comm]
    exact le_iSup H.rel _ (H.rel_mul h r le_rfl)
lemma mem_ideal {p}:p ∈ H.ideal ↔ ∃ D,p ∈ H.rel D :=
  mem_iSup_of_directed H.rel H.rel_mono.directed_le
lemma vanishes:H.ideal ≤ RingHom.ker (eval T.center):= by
  intro p hp
  obtain ⟨D,h⟩:= H.mem_ideal.mp hp
  obtain ⟨y,y0,hy⟩:= H.central D
  have hx:= (mem_blind _).mp h.2 _ hy
  rw [T.at_lift D p y (mem_piece.mp h.1)] at hx
  exact (smul_eq_zero.mp hx).resolve_right y0
variable [Finite σ]
lemma stable (N:ℕ) :
    ∃ D ≥ N,∀ p:MvPolynomial σ K,p.totalDegree ≤ N →
      (p ∈ H.ideal ↔ p ∈ blind (T.moment D) (H.U D)):= by
  have h:(piece σ K N ⊓ iSup H.rel).FG :=
    Module.Finite.iff_fg.mp (finiteDimensional_of_le inf_le_left)
  rw [fg_iff_compact,CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at h
  obtain ⟨_,⟨n,rfl⟩,hn⟩:= h _ (Set.range_nonempty H.rel)
    H.rel_mono.directed_le.directedOn_range inf_le_right
  refine ⟨max n N,le_max_right ..,fun p hp =>
    ⟨fun h => (H.rel_mono (le_max_left n N) (hn ⟨mem_piece.mpr hp,h⟩)).2,
     fun h => H.mem_ideal.mpr ⟨_,mem_piece.mpr (hp.trans (le_max_right ..)),h⟩⟩⟩
open Module
include H in
theorem contradiction [Fintype d] {a:ℝ} (hsa:s < a)
    (semi:∀ L:Submodule K (d→ K),a * finrank K L ≤ B.cost L) :
    False:= by
  obtain ⟨t,n,F,N,anti,start,last,mul,small⟩ :=
    boundary_data T.b T.center H.ideal H.vanishes
      (mul_nonneg (loss_nonneg d a T.m) (Nat.cast_nonneg (Fintype.card d)))
      (sub_pos.mpr hsa)
  let W:= piece σ K n
  let V:= piece σ K (n + T.b)
  have wv:W ≤ V:= piece_mono (Nat.le_add_right ..)
  obtain ⟨D,leD,stable⟩:= H.stable (n + T.b + t.totalDegree)
  let E:= T.moment D ∘ₗ LinearMap.mulRight K t
  have shift {p} (h:p ∈ V):(p * t).totalDegree ≤ n + T.b + t.totalDegree :=
    (totalDegree_mul p t).trans (Nat.add_le_add_right (mem_piece.mp h) _)
  have eq:V ⊓ (colon H.ideal {t}).restrictScalars K =
      V ⊓ blind E (H.U D):= by
    ext p
    exact and_congr_right fun hp =>
      mem_colon_singleton.trans (stable _ (shift hp))
  rw [eq] at last small
  apply small.not_ge
  apply flag_estimate (T.stage D) B hsa.le (H.largest D) semi
    (T.low D) E V W wv F anti start last
  intro i p hp hpw L blind'
  apply T.filtered D L (p * t) ((shift (wv hpw)).trans leD)
  intro q deg van
  rw [mul_right_comm]
  exact (mem_blind E).mp (blind' (mul i p hp hpw q (mem_piece.mpr deg) van))
end Hulls
end Tower
end OAT.CurvePeriods.Frames
end
end
end

-- CurvePeriods.Frames.Proof
section
noncomputable section
namespace OAT.CurvePeriods.Frames
open Arith Matrix Module PolyAction MvPolynomial _root_.OAT.CurvePeriods.Frames.Dist
variable {K d σ:Type} [Field K]
  [Fintype d] [DecidableEq d]
  [Fintype σ] [DecidableEq σ]
namespace Encoding
variable {L:Type} [Field L] [Algebra K L]
  {x:σ→ K} {T:Matrix σ σ L} {B:Matrix d d L} {w:d→ ℝ}
  (e:Encoding x T B w) {n:ℕ}
public structure Shows (F:Tests K L (Dist d σ n K)):Prop where
  spans:F.Spans
  selected (k):F.wt k = e.m ∨
    ∃ j q,e.δ + q.totalDegree ≤ n ∧ F.wt k = w j ∧
      F.row k = series T (e.P j) n q
  full (j q):e.δ + q.totalDegree ≤ n →
    series T (e.P j) n q ∈ F.flag (w j)
lemma full_extend (F:Tests K L (Dist d σ n K)) (j:d) {a:ℕ}
    (h:∀ m:Mon σ a,
      series T (e.P j) n (move T (mono (K:= K) m)) ∈ F.flag (w j))
    {q} (dq:q.totalDegree ≤ a) :
    series T (e.P j) n q ∈ F.flag (w j) :=
  mem_of_move K T e.unit ((F.flag (w j)).comap (series T (e.P j) n)) h dq
lemma show_by_greedy (big:e.δ ≤ n) :
    ∃ G:Framing K (d × Mon σ n),e.Shows (G.tests (block d T n)):= by
  let H:= block d T n
  let M:= d × Mon σ n
  let J:= (d × Mon σ (n - e.δ)) ⊕ M
  let r:Matrix J M K :=
    of (Sum.elim
      (fun jm im => coeffVec n (e.P jm.1 im.1 * mono jm.2) im.2)
      (1:Matrix M M K))
  let wt:J→ ℝ:= Sum.elim (fun jm => w jm.1) (fun _ => e.m)
  let U:= r.map (algebraMap K L) * H
  let A:= Tests.ofMatrix K U wt
  have hu:IsUnit H:= unit_block T e.unit
  have base:U.submatrix Sum.inr id = H:= by
    change (1:Matrix M M K).map (algebraMap K L) * H = _
    rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul]
  have spans:A.Spans:= by
    have h₀:(A.sub Sum.inr).Spans :=
      Tests.ofMatrix_spans K (M:= U.submatrix Sum.inr id)
        (base.symm ▸ linearIndependent_rows_of_isUnit hu) (wt ∘ Sum.inr)
    apply top_unique
    rw [← h₀]
    exact Submodule.span_mono (Set.range_comp_subset_range Sum.inr A.row)
  have le {a b} (ha:a ≤ e.δ) (hb:b ≤ n - e.δ):a + b ≤ n:= by omega
  have row (j m):A.row (Sum.inl (j,m)) = series T (e.P j) n (move T (mono (K:= K) m)) :=
    row_series _ _ wt r _ _
      (fun i => (totalDegree_mul _ _).trans (le (e.deg j i) (degree_mono m)))
      (fun _ _ => rfl)
  obtain ⟨G,sel,full⟩:= Framing.greedy H r wt spans
  refine ⟨G,G.spans H hu,?_,?_⟩
  · intro k
    obtain ⟨(⟨j,m⟩ | _),wt_eq,row_eq⟩:= sel k
    · exact .inr ⟨j,_,le le_rfl (deg_move T (degree_mono m)),wt_eq,
        row_eq.trans (row j m)⟩
    · exact .inl wt_eq
  · intro j q deg
    refine full_extend e _ j (a:= n - e.δ) ?_ (by omega)
    intro m
    rw [← row]
    exact full (Sum.inl (j,m))
lemma show_system (big:e.δ ≤ n) :
    ∃ G:Framing K (d × Mon σ n),e.Shows (G.tests (block d T n)) ∧
      (e.Plain→ G.IsRepeated):= by
  by_cases plain:e.Plain
  swap
  · obtain ⟨G,h⟩:= show_by_greedy e big
    exact ⟨G,h,fun absurd => (plain absurd).elim⟩
  obtain ⟨-,δz,R,eqB,const⟩:= plain
  let C₀:Framing K d:= ⟨R,Framing.unit_from_ext (eqB.symm ▸ e.unitB),w⟩
  let G:= C₀.copies (Mon σ n)
  let F:= G.tests (block d T n)
  have le {a b} (ha:a ≤ e.δ) (hb:b ≤ n):a + b ≤ n:= by omega
  have row (j m):F.row (j,m) = series T (e.P j) n (move T (mono (K:= K) m)):= by
    refine row_series _ _ G.wt G.r _ _
      (fun i => (totalDegree_mul _ _).trans (le (e.deg j i) (degree_mono m))) ?_
    intro i m'
    change R j i * (1:Matrix (Mon σ n) (Mon σ n) K) m m' = _
    simp [one_apply,coeffVec_apply,const,coeff_C_mul,mono,coeff_monomial,
      Mon.val_injective.eq_iff]
  refine ⟨G,⟨G.spans _ (unit_block T e.unit),?_,?_⟩,fun _ => ⟨C₀,rfl⟩⟩
  · rintro ⟨j,m⟩
    exact .inr ⟨j,_,le le_rfl (deg_move T (degree_mono m)),rfl,row j m⟩
  · intro j q deg
    refine full_extend e F j (a:= n) ?_ (by omega)
    intro m
    rw [← row]
    exact F.row_mem_flag (j,m)
lemma atom_center (j) (q:MvPolynomial σ L) (deg:e.δ + q.totalDegree ≤ n) :
    (series T (e.P j) n q).comp (atom n x) =
      (MvPolynomial.eval (algebraMap K L ∘ x) q * e.s) • (Tests.ofMatrix K B w).row j:= by
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply,series_atom _ _ _
    (fun i => (Nat.add_le_add_right (e.deg j i) _).trans deg),
    LinearMap.smul_apply,Tests.ofMatrix_apply,mulVec,dotProduct,smul_eq_mul,mul_assoc]
  simp_rw [e.eval,mul_assoc,← Finset.mul_sum]
namespace Shows
variable {e} {F:Tests K L (Dist d σ n K)}
lemma low (h:e.Shows F) (k):e.m ≤ F.wt k:= by
  rcases h.selected k with eq | ⟨j,_,_,eq,_⟩
  · exact eq.ge
  · rw [eq]; exact e.low j
lemma pulls_atom (h:e.Shows F) :
    (Tests.ofMatrix K B w).Pulls F (atom n x):= by
  intro k
  rcases h.selected k with eq | ⟨j,q,deg,eq,row⟩
  · have span:= Tests.ofMatrix_spans K (linearIndependent_rows_of_isUnit e.unitB) w
    rw [eq,span.flag_eq_top e.low]
    exact Submodule.mem_top
  · rw [row,atom_center e j q deg,eq]
    exact Submodule.smul_mem _ _ ((Tests.ofMatrix K B w).row_mem_flag j)
lemma pulls_shift (h:e.Shows F) {n':ℕ} {F':Tests K L (Dist d σ n' K)}
    (h':e.Shows F') (r:MvPolynomial σ K) (dr:n + r.totalDegree ≤ n') :
    F'.Pulls F (shift n n' r):= by
  intro k
  rcases h.selected k with eq | ⟨j,q,deg,eq,row⟩
  · rw [eq,h'.spans.flag_eq_top h'.low]
    exact Submodule.mem_top
  · rw [row,series_shift _ _ _ (fun i => (Nat.add_le_add_right (e.deg j i) _).trans deg),
      eq]
    refine h'.full _ _ ((Nat.add_le_add_left (totalDegree_mul _ _) _).trans ?_)
    rw [← Nat.add_assoc]
    exact (Nat.add_le_add deg (deg_ex le_rfl)).trans dr
lemma pulls_moment (h:e.Shows F) {p:MvPolynomial σ K} (dp:e.δ + p.totalDegree ≤ n)
    {V:Submodule K (Dist d σ n K)}
    (blind:∀ q:MvPolynomial σ K,q.totalDegree ≤ e.δ→ MvPolynomial.eval x q = 0 →
      ∀ y ∈ V,moment n (p * q) y = 0) :
    (F.restrict V).Pulls (Tests.ofMatrix K B w) ((moment n p).comp V.subtype):= by
  have eq:(shift e.δ n p).comp V.subtype =
      (atom e.δ x).comp ((moment n p).comp V.subtype):= by
    apply LinearMap.ext
    intro y
    exact freeze (fun q dq van => blind q dq van y y.property)
  intro j
  have ex:= atom_center (n:= e.δ) e j 1 (by simp)
  rw [map_one (MvPolynomial.eval _),one_mul] at ex
  apply (Submodule.smul_mem_iff _ e.ne).mp
  rw [← LinearMap.smul_comp,← ex,LinearMap.comp_assoc,← eq,← LinearMap.comp_assoc,
    series_shift T (e.P j) 1 (fun i => by simpa using e.deg j i),one_mul]
  exact (F.pulls_restrict V).mem (h.full _ _ ((Nat.add_le_add_left (deg_ex le_rfl) _).trans dp))
end Shows
end Encoding
variable [NumberField K] {i:RootI K} {A:CmpFamily K} {S:Marks K}
lemma exists_tower [GeometryResults] (ha:A.Converges i S)
    (B:BasisSystem S d) (h:B.toTest.DefinedOver (A.coeff i S)) :
    ∃ (τ:Type) (_:Finite τ),Nonempty (Tower τ B.toTest):= by
  obtain ⟨p,e,plain⟩:= exists_encodings B h
  obtain ⟨b,hb⟩:= Finite.exists_le (fun v => (e v).δ)
  let shape:= fun D => d × Mon p.shape (b + D)
  have one (D):∃ F:TestSystem S (shape D),
      F.Converges ∧ ∀ v,(e v).Shows (F.test v):= by
    choose G shows repeated using
      fun v => (e v).show_system ((hb v).trans (Nat.le_add_right b D))
    refine ⟨_,Framing.stages_converge i ha (poly p.c (b + D)) (poly_mem p.mem _) G
      (fun t => repeated _ (plain t)),?_⟩
    intro v
    rw [Framing.stages_test,poly_here]
    exact shows v
  choose stage cvg shows using one
  refine ⟨p.shape,inferInstance,⟨{
    center:= p.x
    b:= b
    shape:= shape
    m v:= (e v).m
    stage:= stage
    low D v:= (shows D v).low
    cvg:= cvg
    moment D:= moment (b + D)
    lift D:= atom (b + D) p.x
    pulls D v:= (shows D v).pulls_atom
    at_lift D q y deg:= moment_atom (deg.trans (Nat.le_add_left ..)) p.x y
    transition:= ?_
    filtered D V q deg van v:= (shows D v).pulls_moment (Nat.add_le_add (hb v) deg)
      (fun r dr => van r (dr.trans (hb v)))
  }⟩⟩
  intro D D' r dr
  exact ⟨shift (b + D) (b + D') r,
    fun v => (shows D v).pulls_shift (shows D' v) r (by omega),
    fun q deg y => (moment_shift (deg.trans (Nat.le_add_left ..)) r y).symm⟩
open Filter
omit [Fintype σ] [DecidableEq σ] [DecidableEq d] in
lemma Tower.exists_hulls [GeometryResults] {B:TestSystem S d} (T:Tower σ B)
    (s:ℝ) {t:ℕ→ ℝ} (ht:Tendsto t atTop atTop) (x:ℕ→ d→ K)
    (hx:∀ n,x n ≠ 0) (low:∀ n,B.ht (t n) (x n) ≤ s * t n) :
    Nonempty (T.Hulls s):= by
  choose U largest stable using
    fun D => GeometryResults.stableHull (T.stage D) (T.cvg D) s
  refine ⟨{
    U:= U
    largest:= largest
    natural hf y hy:= (stable _).natural (stable _) hf ⟨y,hy,rfl⟩
    central:= ?_
  }⟩
  intro D
  obtain ⟨δ,hd,hup⟩:= (stable D).upper
  have map:= (T.pulls D).eventually_map_low (lt_add_of_pos_right s hd)
  obtain ⟨n,mapn,up⟩:= (ht.eventually (map.and hup)).exists
  exact ⟨x n,hx n,up (mapn ⟨x n,TestSystem.mem_low (low n),rfl⟩)⟩
end OAT.CurvePeriods.Frames
namespace OAT.CurvePeriods
theorem FrameTransfer.assemblyStep [GeometryResults]:FrameTransfer:= by
  intro K _ _ i A S ha
  classical
  by_contra no
  obtain ⟨d,_,B,t,x,s,a,defB,lt,semi,ht,-,hx,low⟩ :=
    GeometryResults.semistable _ no
  obtain ⟨_,_,⟨T⟩⟩:= Frames.exists_tower ha B defB
  obtain ⟨H⟩:= T.exists_hulls s ht x hx low
  exact H.contradiction lt semi
end OAT.CurvePeriods
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  exact @OAT.CurvePeriods.FrameTransfer.assemblyStep
