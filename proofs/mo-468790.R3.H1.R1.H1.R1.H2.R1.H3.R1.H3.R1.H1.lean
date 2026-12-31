import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- CurvePeriods.Seed.Block
section
section
noncomputable section
namespace OAT.CurvePeriods.Seed
open Shape
theorem cut_identity (h k d:ℕ) :
    ∃ w:Fin (d+1)→ ℂ,∀ y:ℕ,k ≤ y→ y ≤ k+d →
    (∑ e:Fin (d+1),w e * op (0:ℂ) (h+e) e y (y+h)) =
      if y = k then 1 else 0:= by
  let r:= -(k:ℂ) - 1
  let v:ℂ:= ↑((k+h).choose h) * Ring.choose (-1:ℂ) d
  refine ⟨fun e => v⁻¹ * ↑((h+e.val).choose h) * Ring.choose r (d-e),?_⟩
  intro y hy hyd
  have cut:Ring.choose (y+r) d = if y = k then Ring.choose (-1:ℂ) d else 0:= by
    split
    next h => rw [h,show (k:ℂ) + r = -1 by dsimp [r]; ring]
    next h =>
      have hr:(y:ℂ) + r = ↑(y-k-1):= by
        rw [Nat.cast_sub (by omega:1 ≤ y-k),Nat.cast_sub hy]
        dsimp [r]
        push_cast
        ring
      rw [hr,Ring.choose_natCast,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  have hv:v ≠ 0:= by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') ?_
    rw [Ring.choose_neg,show 1 + (d:ℂ) - 1 = d by ring,Ring.choose_natCast]
    simp [smul_eq_zero_iff_eq]
  calc
    _ = v⁻¹ * (↑((y+h).choose h) * Ring.choose (y+r) d):= by
      rw [Ring.add_choose_eq _ (Commute.all ..),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]
      simp only [Ring.choose_natCast,Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hn:= Nat.choose_mul (n:= y+h) (Nat.le_add_right h e.val)
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel_left] at hn
      have hc:= congrArg (Nat.cast (R:= ℂ)) hn
      rw [Nat.cast_mul,Nat.cast_mul] at hc
      rw [op_zero,if_pos (by omega),← mul_assoc (↑((y+h).choose h):ℂ),← hc]
      ring
    _ = _:= by
      rw [cut]
      split
      next he =>
        subst y
        exact inv_mul_cancel₀ hv
      next => simp
namespace Cut
public def input (s t b j:ℕ):ℕ:= (b+1) * ((s+1)*t) + j
public def output (s t b j:ℕ):ℕ:= b * (s*t) + j
public def offset (s t b j l:ℕ):ℕ:= input s t b j - output s t b l
public def budget (s t:ℕ):ℕ:= 4 * (s+1)^2 * t
variable {s t b j l:ℕ}
theorem input_lt (hj:j < s*t):input s t b j < (b+2) * ((s+1)*t):= by
  rw [input,show b+2 = (b+1)+1 by omega,Nat.succ_mul (b+1)]
  exact Nat.add_lt_add_left (hj.trans_le (Nat.mul_le_mul_right t (Nat.le_succ _))) _
theorem output_lt (hj:j < s*t):output s t b j < (b+1)*(s*t):= by
  rw [output,Nat.succ_mul b]
  omega
theorem preceding (hl:l < s*t):output s t b l < input s t b j :=
  (output_lt hl).trans_le (by unfold input; rw [Nat.succ_mul s,mul_add]; omega)
theorem add_offset (hl:l < s*t) :
    output s t b l + offset s t b j l = input s t b j :=
  Nat.add_sub_cancel' (preceding hl).le
theorem offset_le (hj:j < s*t):offset s t b j l ≤ b*t + 2*(s+1)*t:= by
  rw [offset,output]
  refine Nat.sub_le_iff_le_add.mpr ((input_lt hj).le.trans ?_)
  rw [← add_assoc _ (b * _) l]
  change _ ≤ b*t + 2*(s+1)*t + b*(s*t) + l
  apply le_trans _ (Nat.le_add_right _ l)
  exact le_of_eq (by ring)
private theorem pair_inj {b' j' n:ℕ} (hj:j < n) (hj':j' < n)
    (e:b*n + j = b'*n + j'):b = b' ∧ j = j':= by
  rcases lt_trichotomy b b' with h|h|h
  · have:= Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega
  · subst b'; omega
  · have:= Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega
theorem input_inj {b' j':ℕ} (hj:j < s*t) (hj':j' < s*t)
    (e:input s t b j = input s t b' j'):b = b' ∧ j = j':= by
  have hm:= Nat.mul_le_mul_right t (Nat.le_succ s)
  obtain ⟨h,k⟩:= pair_inj (hj.trans_le hm) (hj'.trans_le hm) e
  exact ⟨Nat.succ.inj h,k⟩
theorem output_inj {b' j':ℕ} (hj:j < s*t) (hj':j' < s*t)
    (e:output s t b j = output s t b' j'):b = b' ∧ j = j' :=
  pair_inj hj hj' e
public def inWeight (s i:ℕ):ℝ:= s * (i:ℝ)^2
public def outWeight (s k:ℕ):ℝ:= -((s:ℝ)+1) * (k:ℝ)^2
public def score (s i k:ℕ):ℝ:= inWeight s i + outWeight s k
theorem score_window (hj:j < s*t) (hl:l < s*t) {x y:ℕ}
    (he:x = y + offset s t b j l)
    (hscore:score s (input s t b j) (output s t b l) ≤ score s x y) :
    output s t b l ≤ y ∧ y ≤ output s t b l + budget s t:= by
  let i:= input s t b j
  let k:= output s t b l
  let gap:ℝ:= (s:ℝ)*i - ((s:ℝ)+1)*k
  have bounds:0 ≤ gap ∧ 2*gap ≤ budget s t:= by
    have hj':(j:ℝ) ≤ (s:ℝ)*t:= by exact_mod_cast hj.le
    have hl':(l:ℝ) ≤ (s:ℝ)*t:= by exact_mod_cast hl.le
    dsimp only [gap,i,k,input,output,budget]
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hl' (by positivity:(0:ℝ) ≤ s+1),
        show (0:ℝ) ≤ (s:ℝ)*j by positivity]
    · linarith only [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α:= ℝ) s),
        show (0:ℝ) ≤ ((s:ℝ)+1)*l by positivity,
        show (0:ℝ) ≤ (s:ℝ)*t by positivity,Nat.cast_nonneg (α:= ℝ) t]
  have he':(x:ℝ) = i + ((y:ℝ)-k):= by
    have he0:k + offset s t b j l = i:= add_offset hl
    rw [he,← he0]
    push_cast
    ring
  have pow:((y:ℝ)-k-gap)^2 ≤ gap^2:= by
    change score s i k ≤ _ at hscore
    unfold score inWeight outWeight at hscore
    rw [he'] at hscore
    dsimp only [gap]
    linarith only [hscore]
  obtain ⟨lo,hi⟩:= abs_le.mp ((sq_le_sq.mp pow).trans_eq (abs_of_nonneg bounds.1))
  have hlo:(k:ℝ) ≤ y:= by linarith only [lo]
  have hhi:(y:ℝ) ≤ (k:ℝ) + budget s t:= by linarith only [hi,bounds.2]
  exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
public abbrev Choices (s t:ℕ):= Fin (budget s t + 1)
theorem isolate (b:ℕ) (hj:j < s*t) (hl:l < s*t) :
    ∃ w:Choices s t→ ℂ,∀ x y,
    score s (input s t b j) (output s t b l) ≤ score s x y →
    (∑ e,w e * op (0:ℂ) (offset s t b j l + e) e y x) =
      if x = input s t b j ∧ y = output s t b l then 1 else 0:= by
  obtain ⟨w,hw⟩:= cut_identity (offset s t b j l) (output s t b l) (budget s t)
  refine ⟨w,fun x y hxy => ?_⟩
  have eq:output s t b l + offset s t b j l = input s t b j:= add_offset hl
  by_cases h:x = y + offset s t b j l
  · obtain ⟨lo,hi⟩:= score_window hj hl h hxy
    rw [h,hw y lo hi]
    split
    · rw [if_pos (by constructor <;> omega)]
    · rw [if_neg (by omega)]
  · rw [if_neg (by omega)]
    exact Finset.sum_eq_zero (fun _ _ => by rw [op_zero,if_neg (by omega),mul_zero])
end Cut
public abbrev blockShape (M J:Type) [Fintype M] [Fintype J]:Shape where
  W:= Unit
  A:= M × J
  B:= M × J × J
  C:= M × J
open Classical in
public def block (M J:Type) [Fintype M] [Fintype J] (x:(blockShape M J).Idx):ℂ :=
  let p:= x.2.2.1
  if x.2.1 = (p.1,p.2.1) ∧ x.2.2.2 = (p.1,p.2.2) then 1 else 0
public structure Cuts (ι M J:Type) where
  s:ℕ
  t:ι→ ℕ
  name:M→ ι→ ℕ
  inner:J→ ι→ ℕ
  name_inj:Function.Injective name
  inner_inj:Function.Injective inner
  inner_lt:∀ j u,inner j u < s * t u
namespace Cuts
variable {ι M J:Type} (D:Cuts ι M J)
public def input (x:M × J) (u:ι):ℕ :=
  Cut.input D.s (D.t u) (D.name x.1 u) (D.inner x.2 u)
public def output (x:M × J) (u:ι):ℕ :=
  Cut.output D.s (D.t u) (D.name x.1 u) (D.inner x.2 u)
public def offset (m:M) (j l:J) (u:ι):ℕ :=
  Cut.offset D.s (D.t u) (D.name m u) (D.inner j u) (D.inner l u)
public abbrev Choices:= (u:ι)→ Cut.Choices D.s (D.t u)
theorem offset_le (m:M) (j l:J) (u:ι) :
    D.offset m j l u ≤ D.name m u * D.t u + 2*(D.s+1)*D.t u :=
  Cut.offset_le (D.inner_lt ..)
theorem input_inj:Function.Injective D.input:= by
  intro x y h
  have hp (u):= Cut.input_inj (D.inner_lt x.2 u) (D.inner_lt y.2 u) (congrFun h u)
  exact Prod.ext (D.name_inj (funext fun u => (hp u).1))
    (D.inner_inj (funext fun u => (hp u).2))
theorem output_inj:Function.Injective D.output:= by
  intro x y h
  have hp (u):= Cut.output_inj (D.inner_lt x.2 u) (D.inner_lt y.2 u) (congrFun h u)
  exact Prod.ext (D.name_inj (funext fun u => (hp u).1))
    (D.inner_inj (funext fun u => (hp u).2))
variable [Fintype ι]
public def matrix (m:M) (j l:J) (e:D.Choices) (x y:M × J):ℂ :=
  ∏ u:ι,op 0 (D.offset m j l u + e u) (e u) (D.output y u) (D.input x u)
public def score (x y:M × J):ℝ :=
  ∑ u,Cut.score D.s (D.input x u) (D.output y u)
open Classical in
theorem isolate [DecidableEq ι] (m:M) (j l:J) :
    ∃ w:D.Choices→ ℂ,∀ x y,
    D.score (m,j) (m,l) ≤ D.score x y →
    ∑ e,w e * D.matrix m j l e x y = if x = (m,j) ∧ y = (m,l) then 1 else 0:= by
  choose w hw using fun u => Cut.isolate (D.name m u) (D.inner_lt j u) (D.inner_lt l u)
  refine ⟨fun e => ∏ u,w u (e u),fun x y h => ?_⟩
  let v (u):= ∑ e,w u e *
    op (0:ℂ) (D.offset m j l u + e) e (D.output y u) (D.input x u)
  have hv (u) (hu :
      Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
        Cut.score D.s (D.input x u) (D.output y u)) :
      v u = if D.input x u = D.input (m,j) u ∧ D.output y u = D.output (m,l) u then 1 else 0 :=
    hw u _ _ hu
  have total:(∑ e,(∏ u,w u (e u)) * D.matrix m j l e x y) = ∏ u,v u:= by
    simp only [matrix,v,Fintype.prod_sum,Finset.prod_mul_distrib]
  dsimp only
  rw [total]
  split
  next e =>
    obtain ⟨rfl,rfl⟩:= e
    exact Finset.prod_eq_one (fun u _ => (hv u le_rfl).trans (if_pos ⟨rfl,rfl⟩))
  next e =>
    by_contra hn
    have hn' (u):= Finset.prod_ne_zero_iff.mp hn u (Finset.mem_univ _)
    have tight (u:ι) (hu :
        Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
          Cut.score D.s (D.input x u) (D.output y u)) :
        D.input x u = D.input (m,j) u ∧ D.output y u = D.output (m,l) u:= by
      by_contra he
      exact hn' u ((hv u hu).trans (if_neg he))
    have all_le:∀ u ∈ Finset.univ,
        Cut.score D.s (D.input x u) (D.output y u) ≤
          Cut.score D.s (D.input (m,j) u) (D.output (m,l) u):= by
      intro u _
      by_cases hu :
          Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
            Cut.score D.s (D.input x u) (D.output y u)
      · obtain ⟨h1,h2⟩:= tight u hu
        rw [h1,h2]
      · exact (lt_of_not_ge hu).le
    have all_eq:= (Finset.sum_eq_sum_iff_of_le all_le).mp ((Finset.sum_le_sum all_le).antisymm h)
    have hall (u):= tight u (all_eq u (Finset.mem_univ _)).ge
    exact e ⟨D.input_inj (funext fun u => (hall u).1),D.output_inj (funext fun u => (hall u).2)⟩
variable [Fintype M] [Fintype J]
theorem deg_block {X:Shape} {T:X.Idx→ ℂ} (w:X.W)
    (inlet:M × J→ X.A) (outlet:M × J→ X.C)
    (simulate:∀ m j l e,∃ a:X.B→ ℂ,∀ x y,
      ∑ b,a b * T (w,inlet x,b,outlet y) = D.matrix m j l e x y) :
    Deg T (block M J):= by
  classical
  choose a ha using simulate
  choose c hc using fun m j l => D.isolate m j l
  let h:(blockShape M J).B→ X.B→ ℂ :=
    fun p b => ∑ e,c p.1 p.2.1 p.2.2 e * a p.1 p.2.1 p.2.2 e b
  let V (z:(blockShape M J).Idx) :=
    ∑ b,h z.2.2.1 b * T (w,inlet z.2.1,b,outlet z.2.2.2)
  have hr:Res T V:= res_combine_B (fun _ => w) inlet h outlet (fun _ => rfl)
  let wa (x:M × J):= ∑ u,Cut.inWeight D.s (D.input x u)
  let wc (y:M × J):= ∑ u,Cut.outWeight D.s (D.output y u)
  have val (x y:M × J):wa x + wc y = D.score x y:= by
    rw [score]
    exact Finset.sum_add_distrib.symm
  let limit (p:M × J × J):= D.score (p.1,p.2.1) (p.1,p.2.2)
  have reach (z:(blockShape M J).Idx) (hz:limit z.2.2.1 ≤ wa z.2.1 + wc z.2.2.2) :
      V z = block M J z:= by
    rw [val] at hz
    simp only [V,h,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ha]
    exact hc z.2.2.1.1 z.2.2.1.2.1 z.2.2.1.2.2 _ _ hz
  apply hr.deg.trans
  refine deg_face wa wc limit ?_ ?_
  · intro z hn
    have hz:wa z.2.1 + wc z.2.2.2 = limit z.2.2.1:= by
      unfold block at hn
      dsimp only at hn
      split at hn
      next hz => rw [val,hz.1,hz.2]
      next => contradiction
    exact ⟨hz,reach z hz.ge⟩
  · intro z hz hn
    exact lt_of_not_ge fun hge => hn ((reach z hge).trans hz)
end Cuts
namespace Triple
public abbrev shape (M:Type) [Fintype M]:Shape where
  W:= Unit
  A:= M
  B:= M
  C:= M
open Classical in
public def tensor (M:Type) [Fintype M] (x:(shape M).Idx):ℂ :=
  if x.2.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2 then 1 else 0
variable (M K:Type) [Fintype M] [Fintype K]
open OAT.Tensor (bits)
theorem gather_eq:(shape M).gather = 21 * bits M:= by
  change 20 * bits Unit + bits M + 20 * bits M = _
  rw [Tensor.bits_subsingleton]
  ring
private theorem joint_sum
    (f:((shape M).prod (catalystShape K)).Idx→ ℂ) :
    ∑ z,tmul (tensor M) (catalyst K) z * f z =
      ∑ i:M,∑ j:K,f (((),j),(i,j),(i,j),(i,())):= by
  classical
  rw [Shape.sum_pair]
  simp only [tmul_pair,tensor,catalyst,Fintype.sum_prod_type,ite_and]
  simp [ite_mul]
  rfl
private def flow {n:ℕ} (g:Fin n→ ℂ) (x:(freightShape (Fin n) Unit (Fin n)).Idx):ℂ :=
  if x.2.1 = x.2.2.1.1 then pascal (g x.2.1) x.2.2.2.2 x.1 else 0
variable {M K}
private theorem res_flow {n:ℕ} (g:Fin n→ ℂ)
    (addend:M→ Fin n→ K) (hinj:∀ i,Function.Injective (addend i))
    (enc:Fin n→ M→ ℂ) (dec:Fin n→ K→ ℂ)
    (h:∀ a b c:Fin n,∑ i,enc a i * dec b (addend i c) = pascal (g c) a b) :
    Res (tmul (tensor M) (catalyst K)) (flow g):= by
  classical
  refine ⟨Local.mk (fun x w => dec w x.2)
    (fun x a => if x.2 = addend x.1 a then 1 else 0)
    (fun x b => if x.2 = addend x.1 b.1 then 1 else 0)
    (fun x c => enc c.2 x.1),?_⟩
  funext x
  rw [act,joint_sum]
  simp only [Local.kernel,Local.w_mk,Local.a_mk,Local.b_mk,Local.c_mk]
  by_cases e:x.2.1 = x.2.2.1.1
  · simp [flow,e,mul_ite,ite_mul]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · simp [flow,e,mul_ite,ite_mul,(hinj _).eq_iff,Ne.symm e]
open Filter Topology
private theorem deg_of_flow {n:ℕ}
    (h:∀ z:ℂ,z ≠ 0→ Res (tmul (tensor M) (catalyst K))
      (flow (fun a:Fin n => z * (a.val:ℂ)))) :
    Deg (tmul (tensor M) (catalyst K)) (freight (Fin n) Unit (Fin n)):= by
  let f (z:ℂ):= flow (fun a:Fin n => z * (a.val:ℂ))
  have hc:Continuous f:= by
    refine continuous_pi fun x => ?_
    dsimp only [f,flow]
    split
    · unfold pascal; fun_prop
    · exact continuous_const
  have he:freight (Fin n) Unit (Fin n) = f 0:= by
    funext x
    simp [freight,f,flow,pascal_zero,Fin.ext_iff,ite_and,eq_comm]
  rw [he]
  exact mem_closure_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (b:= 𝓝[≠] (0:ℂ))
    (mem_of_superset self_mem_nhdsWithin fun z hz => h z hz)
open Moment in
theorem deg_catalyst (M:Type) [Fintype M] :
    Deg (tmul (tensor M) (catalyst (Fin (2 * Fintype.card M))))
      (freight (Fin (Fintype.card M)) Unit (Fin (Fintype.card M))):= by
  let n:= Fintype.card M
  let e:M ≃ Fin n:= Fintype.equivFin M
  let r (x:M):= ((e x).val:ℂ)
  let t (y:Fin (2*n)):= (y.val:ℂ)
  let addend (x:M) (c:Fin n):Fin (2*n):= ⟨(e x).val + c.val,by omega⟩
  have rinj:Function.Injective r :=
    fun _ _ he => e.injective (Fin.ext (Nat.cast_inj.mp he))
  have hinj (x):Function.Injective (addend x) :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  refine deg_of_flow fun z hz =>
    res_flow _ addend hinj (fun a i => encoder n r z i a) (fun b j => decoder n t z b j) ?_
  intro a b c
  have hg (x:M):t (addend x c) = r x + (c.val:ℂ):= Nat.cast_add ..
  have mv:= via_send (n:= n) (dest:= fun x => addend x c) le_rfl rinj hg hz
  rw [mul_send] at mv
  have h:= Matrix.ext_iff.mpr mv b a
  rw [Matrix.transpose_apply,translateMat_eq_pascal,Matrix.mul_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..
end Triple
open OAT.Tensor (bits bits_congr bits_prod)
public def catalystFee (L:ℕ) (M:Type):ℝ :=
  0.555 * Pace.bend L * (bits M + 1) + 20
namespace Triple
variable (M:Type) [Fintype M]
private theorem bits_double [Nonempty M] :
    bits (Fin (2 * Fintype.card M)) = bits M + 1:= by
  have e:Fintype.card (Fin (2 * Fintype.card M)) = Fintype.card (M × Bool):= by
    simp [mul_comm]
  rw [bits_congr (Fintype.equivOfCardEq e),bits_prod,Tensor.bits_bool]
theorem starts (L:ℕ) [Nonempty M] {size:ℝ}
    (hs:(2 * (Fintype.card M:ℝ)) ^ 4 ≤ Real.exp size) :
    Starts L (tensor M) size (catalystFee L M):= by
  have hM:1 ≤ 2 * (Fintype.card M:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast Fintype.card_pos (α:= M))
  have hs0:0 ≤ size:= Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact (one_le_pow₀ hM).trans hs)
  have:Nonempty (Fin (Fintype.card M)):= ⟨⟨0,Fintype.card_pos⟩⟩
  refine ⟨_,_,_,passive_catalyst _ _ hs0 ?_,_,_,?_,full_freight ..,?_,deg_catalyst M⟩
  · rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    exact (pow_le_pow_right₀ hM (by decide:3 ≤ 4)).trans hs
  · apply fits_freight
    rw [Fintype.card_fin,Fintype.card_unit,Nat.cast_one,mul_one,← sq,← pow_mul]
    apply le_trans _ hs
    exact pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num)) 4
  · rw [gather_eq,gather_freight,Tensor.bits_subsingleton Unit,
      ← bits_congr (Fintype.equivFin M),bits_double,catalystFee]
    exact le_of_eq (by ring)
end Triple
section
variable (M J:Type) [Fintype M] [Fintype J]
theorem gather_block :
    (blockShape M J).gather = 21 * bits (M × J):= by
  change 20 * bits Unit + bits (M × J) + 20 * bits (M × J) = _
  rw [Tensor.bits_subsingleton]
  ring
theorem res_unblock :
    Res (block M J) (tmul (Triple.tensor M) (freight J J Unit)):= by
  refine res_pull (fun _ => ()) id (fun b => b) (fun c => (c.1,c.2.1)) ?_
  rintro ⟨⟨⟨⟩,⟨⟩⟩,⟨a,i⟩,⟨b,j,k⟩,c,l,⟨⟩⟩
  simp [tmul,Triple.tensor,Shape.split,freight,block]
  split_ifs <;> grind
theorem starts_block [Nonempty M] [Nonempty J] (L:ℕ) {size:ℝ}
    (hs:(2 * (Fintype.card (M × J):ℝ)) ^ 4 ≤ Real.exp size) :
    Starts L (block M J) (2 * size) (catalystFee L M):= by
  rw [Fintype.card_prod,Nat.cast_mul] at hs
  have hm:1 ≤ (Fintype.card M:ℝ):= by exact_mod_cast Fintype.card_pos (α:= M)
  have hj:1 ≤ (Fintype.card J:ℝ):= by exact_mod_cast Fintype.card_pos (α:= J)
  have hsJ:(Fintype.card J:ℝ)^4 ≤ Real.exp size:= by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) hs
    exact (le_mul_of_one_le_left (by positivity) hm).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hs0:0 ≤ size:= Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact (one_le_pow₀ hj).trans hsJ)
  have st:Starts L (Triple.tensor M) size (catalystFee L M):= by
    refine Triple.starts M L (le_trans ?_ hs)
    gcongr
    exact le_mul_of_one_le_right (by positivity) hj
  have sj:Starts L (freight J J Unit) size 0 :=
    Starts.of_full (full_freight ..) hs0 (fits_freight _ _ _ (by
      rw [Fintype.card_unit,Nat.cast_one,mul_one,← sq,← pow_mul]; exact hsJ))
  rw [two_mul]
  refine (st.prod sj).of_deg (res_unblock ..).deg ?_
  rw [gather_block,gather_prod st.nonempty sj.nonempty,Triple.gather_eq,gather_freight,
    Tensor.bits_subsingleton Unit,bits_prod]
  exact le_of_eq (by ring)
end
namespace Cuts
variable {ι M J:Type} [Fintype ι] [Fintype M] [Fintype J] [Nonempty M] [Nonempty J]
    (D:Cuts ι M J)
theorem starts (L:ℕ) {X:Shape} {T:X.Idx→ ℂ} (w:X.W)
    (inCode:X.A→ ι→ ℕ) (outCode:X.C→ ι→ ℕ)
    (hin:∀ x,∃ a,inCode a = D.input x)
    (hout:∀ y,∃ c,outCode c = D.output y)
    (sim:∀ m j l (e:D.Choices),∃ f:X.B→ ℂ,∀ a c,
      ∑ b,f b * T (w,a,b,c) =
        ∏ u,op 0 (D.offset m j l u + e u) (e u) (outCode c u) (inCode a u))
    {size loss:ℝ}
    (hs:(2 * (Fintype.card X.A:ℝ)) ^ 4 ≤ Real.exp (size / 2))
    (hl:X.gather - loss ≤ 21 * bits (M × J) - catalystFee L M) :
    Starts L T size loss:= by
  choose inlet hi using hin
  choose outlet ho using hout
  have card:= Fintype.card_le_of_injective inlet
    (fun x y h => D.input_inj (by rw [← hi x,← hi y,h]))
  have st:= starts_block M J L (le_trans (by gcongr) hs)
  rw [mul_div_cancel₀ _ (by norm_num:(2:ℝ) ≠ 0)] at st
  refine st.of_deg (D.deg_block w inlet outlet ?_) (by rwa [gather_block])
  intro m j l e
  obtain ⟨f,hf⟩:= sim m j l e
  exact ⟨f,fun x y => by rw [hf,hi,ho]; rfl⟩
end Cuts
section
variable {L:ℕ} (p:Pace L) (d:Type) [Fintype d]
public abbrev slowShape:Shape where
  W:= Unit
  A:= SlowMono p d
  B:= SlowOps p d
  C:= SlowMono p d
public def slowTensor (x:(slowShape p d).Idx):ℂ :=
  slow x.2.2.1 x.2.2.2 x.2.1
theorem Bundle.unpack (b:Bundle) :
    Res (b.tensor p d) (tmul (slowTensor p d) (freight b.A b.A b.W)):= by
  refine res_pull Prod.snd id id id ?_
  intro y
  have hscale (z:ℂ) (u:Prop) (du dv:Decidable u) :
      z * @ite ℂ u du 1 0 = @ite ℂ u dv z 0:= by
    have h:du = dv:= Subsingleton.elim _ _
    subst dv
    split <;> simp
  simp [tensor,tensorOver,tmul,split,freight,slowTensor]
  refine hscale ?_ ?_ ?_ ?_
theorem Bundle.gather_unpack (b:Bundle) :
    (b.shape p d).gather = ((slowShape p d).prod (freightShape b.A b.A b.W)).gather:= by
  change _ = 20 * bits (Unit × b.W) +
    bits (SlowMono p d × b.A) + 20 * bits (SlowMono p d × b.A × b.W)
  rw [bits_prod Unit,Tensor.bits_subsingleton Unit,zero_add]
  rfl
theorem Bundle.starts (b:Bundle) (hb:b.Small p)
    {loss:ℝ} (h:Starts L (slowTensor p d) (p.light / 2) loss) :
    Starts L (b.tensor p d) p.light loss:= by
  have hs:0 ≤ p.light:= by unfold Pace.light; positivity
  have hf:Fits (freightShape b.A b.A b.W) (p.light / 2):= by
    apply fits_freight
    have hw:1 ≤ (Fintype.card b.W:ℝ):= by exact_mod_cast Fintype.card_pos (α:= b.W)
    have ha:(Fintype.card b.A:ℝ) ≤ Real.exp (p.light / 100) :=
      le_trans (le_mul_of_one_le_right (by positivity) hw) hb
    rw [mul_assoc]
    calc
      _ ≤ (Real.exp (p.light / 100) * Real.exp (p.light / 100))^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul ha hb (by positivity) (by positivity)) _
      _ ≤ _:= by
        rw [← Real.exp_add,← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
  have hs:= h.prod (Starts.of_full (full_freight ..) (by positivity) hf)
  rw [add_halves,add_zero] at hs
  exact hs.of_deg (b.unpack p d).deg (by rw [gather_unpack])
end
end OAT.CurvePeriods.Seed
end
end
end

-- CurvePeriods.Seed.Interpolation
section
section
noncomputable section
namespace OAT.CurvePeriods.Seed
namespace Diagonal
section
open Polynomial
private theorem finite_jets {F:Type} [Field F] [Fintype F] (f:F[X])
    (b:ℕ) (small:f.natDegree < Fintype.card F * b)
    (h:∀ x:F,∀ j < b,(taylor x f).coeff j = 0) :
    f = 0:= by
  have dvd (x:F):(X - C x)^b ∣ f:= by
    have:= map_dvd (taylorAlgHom (-x)) (X_pow_dvd_iff.mpr (h x))
    simpa [taylor_taylor,sub_eq_add_neg] using this
  have prod:(∏ x:F,(X-C x)^b) ∣ f:= by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ?_) (fun x _ => dvd x)
    exact (pairwise_coprime_X_sub_C Function.injective_id hxy).pow
  by_contra hne
  have large:= natDegree_le_of_dvd prod hne
  rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow b)] at large
  apply small.not_ge
  simpa [natDegree_pow] using large
private theorem digits {p d b:ℕ} (hp:p.Prime) (hd:d ≤ p*b)
    (f:Fin d→ ℤ)
    (h:∀ r:ℕ,r < p→ ∀ j < b,
      (p:ℤ) ∣ ∑ i,pascal (r:ℤ) j i.val * f i)
    (i:Fin d):(p:ℤ) ∣ f i:= by
  have:Fact p.Prime:= ⟨hp⟩
  let c:= Int.castRingHom (ZMod p)
  let g:= polyOfCoeffs (c ∘ f)
  have hg:g.natDegree < d:= polyOfCoeffs_natDegree _ (by have:= i.isLt; omega)
  have eq:g = 0:= by
    apply finite_jets g b
    · rw [ZMod.card]
      exact hg.trans_le hd
    intro x j hj
    have hw:c (∑ i,pascal (x.val:ℤ) j i.val * f i) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h x.val x.val_lt j hj)
    simp only [map_sum,map_mul,map_pascal,map_natCast,ZMod.natCast_zmod_val] at hw
    rw [pascal_apply _ _ _ hg]
    simpa only [g,polyOfCoeffs_coeff,Function.comp_apply] using hw
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have hc:g.coeff i = c (f i):= polyOfCoeffs_coeff (c ∘ f) i
  rw [eq,coeff_zero] at hc
  exact hc.symm
end
variable {p m:ℕ}
section
variable {D:Fin (m+1)→ ℕ}
private def sliceAt (r:ℤ) (d:ℕ) (f:Monos D→ ℤ)
    (a:Monos (fun i => D (Fin.succ i))):ℤ :=
  ∑ i:Fin (D 0),pascal r d i.val * f (Fin.cons i a)
private theorem jet_sliceAt (r t:ℤ) (d:ℕ) (j:Fin m→ ℕ)
    (f:Monos D→ ℤ) :
    boxJet (fun _ => t) j (sliceAt r d f) =
      ∑ e:Fin (D 0),pascal (r-t) d e.val *
        boxJet (fun _ => t) (Fin.cons e.val j) f:= by
  simp only [boxJet,sliceAt,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm,
      ← (Fin.consEquiv (fun i => Fin (D i))).sum_comp,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show pascal r d i.val = _ from
      (congrArg (fun x => pascal x d i.val) (sub_add_cancel r t).symm).trans
        (pascal_add _ _ d i),
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [jetRow,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  ring!
end
variable {D J:Fin m→ ℕ}
private def vanish (p:ℕ) (J:Fin m→ ℕ) {D:Fin m→ ℕ}
    (f:Monos D→ ℤ) (n:ℕ):Prop :=
  ∀ t:ℕ,t < p^m→ ∀ j,(∀ i,j i < J i) →
    (p:ℤ)^n ∣ boxJet (fun _ => t) j f
private def Bound (p:ℕ) (D J:Fin m→ ℕ):Prop :=
  ∀ n (f:Monos D→ ℤ),vanish p J f ((∑ i,D i) + n) →
    ∀ a,(p:ℤ)^n ∣ f a
private theorem bound_of_one (hp:p.Prime)
    (h:∀ f:Monos D→ ℤ,vanish p J f ((∑ i,D i) + 1)→ ∀ a,(p:ℤ) ∣ f a) :
    Bound p D J:= by
  have p0:(p:ℤ) ≠ 0:= by exact_mod_cast hp.ne_zero
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf a
    have hf1:vanish p J f ((∑ i,D i)+1) :=
      fun t ht j hj => dvd_trans (pow_dvd_pow _ (by omega)) (hf t ht j hj)
    choose g hg using h f hf1
    rw [pow_succ',hg a,mul_dvd_mul_iff_left p0]
    refine ih g ?_ a
    intro t ht j hj
    specialize hf t ht j hj
    have lin:boxJet (fun _ => (t:ℤ)) j f = p * boxJet (fun _ => (t:ℤ)) j g:= by
      unfold boxJet
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hg,mul_left_comm]
    rwa [lin,← Nat.add_assoc,pow_succ',mul_dvd_mul_iff_left p0] at hf
private theorem Bound.on_residue (hp:p.Prime) (h:Bound p D J)
    (r:ℤ) (f:Monos D→ ℤ)
    (hf:∀ u:ℕ,u < p^m→ ∀ j,(∀ i,j i < J i) →
      (p:ℤ)^(2*(∑ i,D i)+1) ∣ boxJet (fun _ => (p:ℤ)*u + r) j f)
    (a:Monos D):(p:ℤ) ∣ f a:= by
  let g (b:Monos D) :=
    (p:ℤ)^(∑ i,inds b i) * boxJet (fun _ => r) (inds b) f
  have vg:vanish p J g ((∑ i,D i) + ((∑ i,D i)+1)):= by
    intro u hu j hj
    unfold g
    rw [boxJet_scale,← boxJet_add,← Nat.add_assoc,← two_mul]
    exact dvd_mul_of_dvd_right (hf u hu j hj) _
  have v (b:Monos D):(p:ℤ) ∣ boxJet (fun _ => r) (inds b) f:= by
    have le:(∑ i,inds b i) ≤ ∑ i,D i :=
      Finset.sum_le_sum fun i _ => (b i).isLt.le
    have p0:(p:ℤ) ≠ 0:= by exact_mod_cast hp.ne_zero
    apply (mul_dvd_mul_iff_left (pow_ne_zero (∑ i,inds b i) p0)).mp
    rw [← pow_succ]
    exact dvd_trans (pow_dvd_pow _ (Nat.succ_le_succ le)) (h _ _ vg b)
  rw [← boxJet_zero a f,← neg_add_cancel (fun _ => r),boxJet_add]
  exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (v b) _
public def Room (p:ℕ) (D J:Fin m→ ℕ):Prop :=
  ∀ i,∃ b:ℕ,D i ≤ p*b ∧
    b + 2 * (∑ j,if i < j then D j else 0) ≤ min (J i) (D i)
private theorem Room.tail {D J:Fin (m+1)→ ℕ}
    (h:Room p D J) :
    Room p (fun i => D i.succ) (fun i => J i.succ):= by
  intro i
  simpa [Fin.sum_univ_succ] using h i.succ
private theorem bound (hp:p.Prime) (room:Room p D J):Bound p D J:= by
  induction m with
  | zero =>
    intro n f hf a
    have h:= hf 0 (by simp) (inds a) (by intro i; exact Fin.elim0 i)
    simpa only [Nat.cast_zero,← Pi.zero_def,boxJet_zero,Finset.univ_eq_empty,
      Finset.sum_empty,zero_add] using h
  | succ m ih =>
    obtain ⟨b,cover,loss⟩:= room 0
    simp [Fin.sum_univ_succ] at loss
    apply bound_of_one hp
    intro f hf a
    obtain ⟨⟨i,a'⟩,rfl⟩:= (Fin.consEquiv (fun k => Fin (D k))).surjective a
    refine digits hp cover (fun x => f (Fin.cons x a')) ?_ i
    intro r hr d hd
    change (p:ℤ) ∣ sliceAt r d f a'
    apply (ih room.tail).on_residue hp r
    intro u hu j hj
    rw [jet_sliceAt]
    apply Finset.dvd_sum
    intro e _
    by_cases low:e.val < J 0
    ·
      have ht:p*u+r < p^(m+1):= calc
        _ < p*u+p:= Nat.add_lt_add_left hr _
        _ ≤ _:= by rw [← Nat.mul_succ,pow_succ']; exact Nat.mul_le_mul_left _ hu
      have ok:∀ k:Fin (m+1),Fin.cons (α:= fun _ => ℕ) e.val j k < J k:= by
        intro k
        cases k using Fin.cases with
        | zero => simpa using low
        | succ k => simpa using hj k
      have near:= hf _ ht _ ok
      rw [Nat.cast_add,Nat.cast_mul,Fin.sum_univ_succ] at near
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega)) near) _
    ·
      refine dvd_mul_of_dvd_left ?_ _
      rw [pascal,show (r:ℤ)-(p*u+r) = p*(-(u:ℤ)) by ring,mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
end Diagonal
section
variable {I S R:Type} [Fintype I] (D J:I→ ℕ)
public def jetMatrix [CommSemiring R] (center:S→ I→ R) :
    Matrix (S × Monos J) (Monos D) R :=
  Matrix.of fun w => jetRow (center w.1) (inds w.2)
variable [DecidableEq I]
public def Reads (center:S→ I→ ℂ):Prop :=
  Function.Injective (jetMatrix D J center).mulVec
theorem Reads.decoder [Fintype S] {D J:I→ ℕ} {center:S→ I→ ℂ}
    (h:Reads D J center) :
    ∃ dec:Monos D→ S × Monos J→ ℂ,∀ a b:Monos D,
      ∑ w,dec a w * jetRow (center w.1) (inds w.2) b = if a = b then 1 else 0:= by
  classical
  let A:= jetMatrix D J center
  have hinj:Function.Injective (Matrix.toLin' A):= h
  obtain ⟨g,hg⟩:= (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let B:= LinearMap.toMatrix' g
  have he:B * A = 1:= by
    apply Matrix.toLin'.injective
    simpa [Matrix.toLin'_mul,B]
  exact ⟨fun a w => B a w,fun a b => by
    simpa [Matrix.mul_apply,A,jetMatrix,Matrix.one_apply]
      using congrArg (fun M => M a b) he⟩
end
namespace Diagonal
variable {p m:ℕ} {D J:Fin m→ ℕ}
private theorem diagonal (hp:p.Prime) (room:Room p D J) :
    Reads D J (fun (t:Fin (p^m)) _ => (t.val:ℂ)):= by
  let A:= jetMatrix D J (fun (t:Fin (p^m)) _ => (t.val:ℤ))
  have int:Function.Injective A.mulVec:= by
    apply (injective_iff_map_eq_zero A.mulVecLin).mpr
    intro f hf
    funext a
    obtain ⟨n,hn⟩:= pow_unbounded_of_one_lt (f a).natAbs hp.one_lt
    have dvd:(p:ℤ)^n ∣ f a:= by
      refine bound hp room n f ?_ a
      intro t ht j hj
      rw [show boxJet (fun _ => (t:ℤ)) j f = 0 from
        congrFun hf (⟨t,ht⟩,fun i => ⟨j i,hj i⟩)]
      exact dvd_zero _
    change f a = 0
    by_contra he
    exact hn.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero dvd he)
  rw [Reads,Matrix.mulVec_injective_iff]
  rw [Matrix.mulVec_injective_iff] at int
  convert linearIndependent_algebraMap_comp_iff (S:= ℂ) |>.mpr int using 1
  ext a ⟨t,j⟩
  simp only [A,jetMatrix,Matrix.col_apply,Matrix.of_apply,Function.comp_apply,map_jetRow]
  simp [Function.comp_def]
theorem interpolate (hp:p.Prime) (room:Room p D J)
    {S:Type} (center:S→ Fin m→ ℂ)
    (hc:∀ t:ℕ,t < p^m→ ∃ s,center s = fun _ => (t:ℂ)) :
    Reads D J center:= by
  intro f g he
  apply diagonal hp room
  funext w
  obtain ⟨s,hs⟩:= hc w.1.val w.1.isLt
  have hs':boxJet (center s) (inds w.2) f = boxJet (center s) (inds w.2) g :=
    congrFun he (s,w.2)
  rw [hs] at hs'
  exact hs'
end Diagonal
theorem isOpen_reads {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    (D J:I→ ℕ) :
    IsOpen {center:S→ I→ ℂ | Reads D J center}:= by
  simp only [Reads,Matrix.mulVec_injective_iff]
  have cont:Continuous (fun center:S→ I→ ℂ => (jetMatrix D J center).col):= by
    refine continuous_pi fun a => continuous_pi fun w => ?_
    simp only [Matrix.col_apply,jetMatrix,Matrix.of_apply,jetRow,pascal]
    fun_prop
  have h:IsOpen {f:Monos D→ (S × Monos J→ ℂ) | LinearIndependent ℂ f} :=
    isOpen_setOfPred_linearIndependent
  exact h.preimage cont
section
variable {I S:Type} [Fintype I] [DecidableEq I] [Fintype S] {D J:I→ ℕ}
  {center:S→ I→ ℂ}
theorem Reads.row (h:Reads D J center) (f:Monos D→ ℂ) :
    ∃ c:S × Monos J→ ℂ,∀ b:Monos D,
      ∑ w,c w * jetRow (center w.1) (inds w.2) b = f b:= by
  obtain ⟨dec,hd⟩:= h.decoder
  refine ⟨fun w => ∑ a,f a * dec a w,fun b => ?_⟩
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hd]
  simp
theorem Reads.expand_op (h:Reads D J center) (x:I→ ℂ) (a:I→ ℕ) :
    ∃ c:S × Monos J→ ℂ,∀ (b k:I→ ℕ) (u:Monos D),
      ∏ i,op (x i) (a i) (b i) (k i) (u i).val =
      ∑ w,c w * ∏ i,op (center w.1 i) (w.2 i).val (b i) (k i) (u i).val:= by
  obtain ⟨c,hc⟩:= h.row (jetRow x a)
  refine ⟨c,fun b k u => ?_⟩
  let v:Monos D:= fun i =>
    ⟨(u i).val - (k i - b i),lt_of_le_of_lt (Nat.sub_le ..) (u i).isLt⟩
  simp only [op_flat,Finset.prod_mul_distrib]
  change _ * jetRow x a v = _
  rw [← hc,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
end
end OAT.CurvePeriods.Seed
end
end
end

-- CurvePeriods.Seed.Start
section
section
noncomputable section
namespace OAT.CurvePeriods.Seed
open Filter Topology Pace Shape
open OAT.Tensor (bits bits_eq bits_pi bits_fun bits_prod)
theorem bits_on_fun (X Y:Type) [Fintype X] :
    bits (X→ Y) = Fintype.card X * bits Y:= by
  rw [bits_fun,Nat.card_eq_fintype_card]
theorem bits_compare {X Y:Type} [Fintype X] [Fintype Y] {δ:ℝ}
    (hδ:0 ≤ δ)
    (h:(Fintype.card X:ℝ) ≤ Fintype.card Y * (1 + δ)) :
    bits X ≤ bits Y + 2 * δ:= by
  rcases isEmpty_or_nonempty X with _|_
  · rw [Tensor.bits_subsingleton]
    exact add_nonneg (Tensor.bits_nonneg _) (by positivity)
  have hx:0 < (Fintype.card X:ℝ):= by positivity
  have hy:= pos_of_mul_pos_left (hx.trans_le h) (by positivity)
  rw [bits_eq,bits_eq]
  apply le_trans (Real.logb_le_logb_of_le (by norm_num) hx h)
  rw [Real.logb_mul hy.ne' (by positivity)]
  gcongr
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
  apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
  linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
    (by norm_num:(0:ℝ) < 2)) hδ]
theorem bits_compare_nat {X Y:Type} [Fintype X] [Fintype Y]
    (h:Fintype.card X ≤ Fintype.card Y):bits X ≤ bits Y:= by
  simpa using bits_compare (X:= X) (Y:= Y) (le_refl 0) (by simpa)
theorem bits_pow2 (a:ℕ) :
    bits (Fin (2^a)) = (a:ℝ):= by
  rw [bits_eq,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow]
  norm_num
theorem bits_compare_fin {a b:ℕ} {δ:ℝ} (hδ:0 ≤ δ)
    (h:(a:ℝ) ≤ b * (1 + δ)):bits (Fin a) ≤ bits (Fin b) + 2*δ :=
  bits_compare hδ (by simpa)
theorem bits_block {s:ℕ} (hs:0 < s) (t:ℕ) :
    bits (Fin ((s + 2)*t)) ≤ bits (Fin (s*t)) + 4 / s:= by
  rw [show (4:ℝ) / s = 2 * (2 / s) by ring]
  apply bits_compare_fin (by positivity)
  push_cast
  apply le_of_eq
  field_simp
theorem bits_simplex (d:Type) [Fintype d] (n:ℕ) :
    bits (Simplex d n) ≤ Fintype.card d * bits (Fin (n+1)):= by
  classical
  rw [← bits_on_fun]
  let enc (x:Simplex d n) (j:d):Fin (n+1):= ⟨x.val j,Nat.lt_succ_of_le (x.le j)⟩
  exact bits_compare_nat (Fintype.card_le_of_injective enc
    (fun _ _ h => Simplex.ext (funext fun j => congrArg Fin.val (congrFun h j))))
theorem bits_simplex_split (d:Type) [Fintype d] {n k q:ℕ} (hq:0 < q) (hn:n ≤ k * q) :
    bits (Simplex d n) ≤ bits (Simplex d k) + Fintype.card d * bits (Fin q):= by
  classical
  have:= Fin.pos_iff_nonempty.mp hq
  let enc (x:Simplex d n):Simplex d k × (d→ Fin q) :=
    (⟨fun j => x.val j / q,Nat.le_of_mul_le_mul_right (by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans (x.bound.trans hn)) hq⟩,
     fun j => ⟨_,Nat.mod_lt (x.val j) hq⟩)
  rw [← bits_on_fun,← bits_prod]
  apply bits_compare_nat
  refine Fintype.card_le_of_injective enc fun x y h => Simplex.ext (funext fun j => ?_)
  simpa [enc,Nat.mod_add_div] using congrArg
    (fun z:Simplex d k × (d→ Fin q) => (z.2 j).val + q * z.1.val j) h
variable {L:ℕ}
namespace SlowCuts
public def s (L:ℕ):= (2 ^ (L^2))^6
public def k (L:ℕ):= s L ^ 2
theorem s_pos (L:ℕ):0 < s L:= by unfold s; positivity
theorem k_pos (L:ℕ):0 < k L:= pow_pos (s_pos _) _
variable (d:Type) [Fintype d]
public abbrev Blocks (L:ℕ):= Samples L→ Simplex d (k L)
public abbrev Inner (t:Samples L→ ℕ):= (i:Samples L)→ d→ Fin (s L * t i)
public def cuts (t:Samples L→ ℕ):Cuts (Samples L × d) (Blocks d L) (Inner d t) where
  s:= s L
  t a:= t a.1
  name b a:= (b a.1).val a.2
  inner j a:= (j a.1 a.2).val
  name_inj _ _ h:= funext fun i => Simplex.ext (funext fun z => congrFun h (i,z))
  inner_inj _ _ h:= funext fun i => funext fun z => Fin.ext (congrFun h (i,z))
  inner_lt j a:= (j a.1 a.2).isLt
public def index (p:Pace L) (a:SlowMono p d) (u:Samples L × d):ℕ :=
  (a u.1).val u.2
public structure FitsLen (p:Pace L) (t:Samples L→ ℕ):Prop where
  len (i):slowLen p i = (k L + 2*Fintype.card d) * ((s L + 1) * t i)
  big:1 + 20 * Fintype.card d ≤ 2 ^ (L^2)
variable {d} {p:Pace L} {t:Samples L→ ℕ}
namespace FitsLen
variable (f:FitsLen d p t)
include f
theorem pos (i):0 < t i :=
  Nat.pos_of_ne_zero fun he =>
    (slowLen_pos p i).ne' (by rw [f.len,he,mul_zero,mul_zero])
theorem input_le (x:Blocks d L × Inner d t) (i) :
    ∑ z,(cuts d t).input x (i,z) ≤ slowLen p i:= by
  rw [f.len]
  calc
    _ ≤ ∑ z:d,((x.1 i).val z + 2) * ((s L + 1) * t i) :=
      Finset.sum_le_sum fun z _ => (Cut.input_lt (x.2 i z).isLt).le
    _ ≤ _:= by
      rw [← Finset.sum_mul,Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm _ 2]
      gcongr
      exact (x.1 i).bound
theorem output_le (x:Blocks d L × Inner d t) (i) :
    ∑ z,(cuts d t).output x (i,z) ≤ slowLen p i :=
  le_trans (Finset.sum_le_sum fun z _ => (Cut.preceding (x.2 i z).isLt).le) (f.input_le x i)
private theorem margin (i) :
    (1 + 20 * Fintype.card d) * k L * t i ≤ slowGrowth p i:= by
  rw [slowGrowth,f.len,Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ ≤ 2 ^ (L^2) * k L * t i * (2 ^ (L^2))^5:= by gcongr; exact f.big
    _ = k L * (s L * t i):= by rw [s]; ring
    _ ≤ _:= by gcongr <;> omega
omit [Fintype d] f in
private theorem bound (L:ℕ) :
    2 * (s L + 1) + 4 * (s L + 1)^2 ≤ 20 * k L:= by
  rw [k]
  nlinarith [s_pos L]
theorem order (b:Blocks d L) (j l:Inner d t) (e:(cuts d t).Choices) (i) :
    ∑ z,((cuts d t).offset b j l (i,z) + (e (i,z)).val) ≤ slowGrowth p i:= by
  refine le_trans ?_ (f.margin i)
  calc
    _ ≤ ∑ z,((b i).val z + 20 * k L) * t i:= Finset.sum_le_sum fun z _ => by
      apply le_trans (Nat.add_le_add ((cuts d t).offset_le ..) (Nat.lt_succ_iff.mp (e (i,z)).isLt))
      rw [Cut.budget,← add_mul,← add_mul,add_assoc]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (bound L) _)
    _ ≤ _:= by
      rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul]
      apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (b i).bound _))
      exact le_of_eq (by ring)
theorem simulate (b:Blocks d L) (j l:Inner d t) (e:(cuts d t).Choices) :
    ∃ w:(slowShape p d).B→ ℂ,∀ a c,
      ∑ o,w o * slowTensor p d ((),a,o,c) =
        ∏ u,op 0 ((cuts d t).offset b j l u + e u) (e u) (index d p c u) (index d p a u):= by
  classical
  let b':(slowShape p d).B:= fun i =>
    (⟨_,f.order b j l e i⟩,⟨fun z => (e (i,z)).val,
      le_trans (Finset.sum_le_sum fun _ _ => Nat.le_add_left ..) (f.order b j l e i)⟩)
  refine ⟨fun o => if o = b' then 1 else 0,fun a c => ?_⟩
  rw [Fintype.prod_prod_type]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rfl
private theorem len_le (i) :
    slowLen p i ≤ k L * ((s L + 2)*t i):= by
  have hd:4 * Fintype.card d ≤ s L :=
    le_trans (by have:= f.big; omega) (Nat.le_self_pow (by decide:6 ≠ 0) (2 ^ (L^2)))
  rw [f.len,← mul_assoc,← mul_assoc _ (s L + 2)]
  apply Nat.mul_le_mul_right
  rw [k]
  nlinarith [s_pos L]
theorem nonempty_part (i):Nonempty (Fin (s L * t i)) :=
  Fin.pos_iff_nonempty.mp (mul_pos (s_pos _) (f.pos _))
theorem bit_loss :
    bits (SlowMono p d) ≤ bits (Blocks d L × Inner d t) + 4 * Fintype.card d:= by
  have:= f.nonempty_part
  have sm:m L ≤ s L:= by
    rw [s,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_self_pow (by decide:2 ≠ 0) L).trans
      (Nat.le_mul_of_pos_right _ (by decide)))
  rw [bits_prod,SlowMono,Blocks,Inner,bits_pi,bits_pi,bits_pi]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    bits_simplex_split d (mul_pos (by omega) (f.pos i)) (f.len_le i)) ?_
  rw [Finset.sum_add_distrib,add_assoc]
  gcongr
  simp only [bits_on_fun]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (bits_block (s_pos L) (t i)) (Nat.cast_nonneg _)) ?_
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Samples,
    Fintype.card_fin,nsmul_eq_mul]
  gcongr 1
  have:= s_pos L
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sm) (by positivity))
  exact le_of_eq (by ring)
theorem starts
    (hs:(2 * (Fintype.card (SlowMono p d):ℝ))^4 ≤ Real.exp (p.light / 2 / 2))
    (hl:catalystFee L (Blocks d L) + 84 * Fintype.card d ≤ (L:ℝ)^10) :
    Starts L (slowTensor p d) (p.light / 2) ((L:ℝ)^10):= by
  classical
  have:= f.nonempty_part
  refine (cuts d t).starts L () (index d p) (index d p) ?_ ?_ f.simulate hs ?_
  · exact fun x => ⟨fun i => ⟨_,f.input_le x i⟩,rfl⟩
  · exact fun x => ⟨fun i => ⟨_,f.output_le x i⟩,rfl⟩
  · rw [gather,slowShape]
    dsimp only
    rw [Tensor.bits_subsingleton]
    linarith only [f.bit_loss,hl]
end FitsLen
variable (d)
theorem block_bits (L:ℕ) :
    bits (Blocks d L) ≤ m L * (Fintype.card d * (12 * (L:ℝ)^2 + 1)):= by
  rw [Blocks,bits_on_fun,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ((bits_simplex d _).trans ?_) (by positivity)
  gcongr
  have h:= bits_pow2 (12*L^2+1)
  push_cast at h
  rw [← h]
  refine bits_compare_nat ?_
  rw [Fintype.card_fin,Fintype.card_fin,pow_succ,
    show 12*L^2 = L^2*6*2 by ring,pow_mul,pow_mul 2]
  exact (Nat.add_le_add_left (k_pos L) _).trans_eq (mul_two (k L)).symm
theorem eventually_fee :
    ∀ᶠ L:ℕ in atTop,
      catalystFee L (Blocks d L) + 84 * Fintype.card d ≤ (L:ℝ)^10:= by
  filter_upwards [(bend_small 2).eventually (ge_mem_nhds zero_lt_one),
    (bend_small 0).eventually (ge_mem_nhds zero_lt_one),
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one),
    (tendsto_pow_atTop (by decide:10 ≠ 0)).eventually_ge_atTop (21+92*Fintype.card d)]
    with L h2 h0 hb hl
  have hL:21 + 92 * Fintype.card d ≤ (L:ℝ)^10:= by exact_mod_cast hl
  unfold catalystFee
  have hd:= Nat.cast_nonneg (α:= ℝ) (Fintype.card d)
  linarith only [mul_le_mul_of_nonneg_left (block_bits d L) (bend_nonneg L),
    mul_le_mul_of_nonneg_right h2 hd,mul_le_mul_of_nonneg_right h0 hd,hd,hb,hL]
theorem eventually_starts :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,
      Starts L (slowTensor p d) (p.light / 2) ((L:ℝ)^10):= by
  filter_upwards [eventually_fee d,tendsto_m.eventually_ge_atTop (1+20*Fintype.card d)] with L hl hb
  have:= k_pos L
  filter_upwards [eventually_dvd L (d:= (k L + 2*Fintype.card d) * (s L + 1)) (by positivity),
    (((Sublight.const 2).mul (slowMono_sublight d L)).pow 4).bound
      (by norm_num:(0:ℝ) < 1/4)] with p hd hs
  choose t ht using fun i => show _ ∣ slowLen p i from dvd_mul_of_dvd_right (hd i) _
  have f:FitsLen d p t :=
    ⟨fun i => (ht i).trans (mul_assoc ..),hb.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide:2 ≠ 0) _))⟩
  exact f.starts (hs.trans_eq (congrArg Real.exp (by ring))) hl
end SlowCuts
theorem bundle_starts (d:Type) [Fintype d] :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,∀ b:Bundle,b.Small p →
      Starts L (b.tensor p d) p.light ((L:ℝ)^10):= by
  filter_upwards [SlowCuts.eventually_starts d] with L h
  filter_upwards [h] with p hp b hb
  exact b.starts p d hb hp
theorem bundle_passive (d:Type) [Fintype d] (L:ℕ) :
    ∀ᶠ p in fast L,∀ b:Bundle,b.Small p →
      Passive L (b.tensor p d) p.light (b.shape p d).gather:= by
  filter_upwards [eventually_bundle_card d L,(slowHeight_sublight d L).bound_one] with p hc hh b hb
  exact {
    card:= (hc b hb).trans (Real.exp_le_exp.mpr (by linarith [p.light_pos]))
    norm z:= (norm_bundle p d b z).trans hh
    integer z:= Subring.mem_bot.mpr ⟨_,b.map_tensorOver p d (Int.castRingHom ℂ) z⟩
    price:= price_gather L _
  }
theorem radix {b n t:ℕ} (h:t < b^n) :
    ∃ z:Fin n→ Fin b,(t:ℂ) = ∑ i,((z i).val:ℂ) * (b:ℂ) ^ i.val:= by
  obtain ⟨z,hz⟩:= finFunctionFinEquiv.surjective (⟨t,h⟩:Fin (b^n))
  have he:= (finFunctionFinEquiv_apply z)
  rw [hz] at he
  exact ⟨z,by exact_mod_cast he⟩
theorem eventually_tail (L:ℕ) :
    ∀ᶠ p in fast L,∀ i,4 * (∑ j,if i < j then p.D j else 0) ≤ extra p i:= by
  filter_upwards [D_tail_le L (↑((2:ℕ) ^ (L^2) * 4):ℝ)] with p hp i
  have h:2 ^ (L^2) * 4 * ∑ j ∈ Finset.Ioi i,p.D j ≤ p.D i:= by exact_mod_cast hp i
  rw [← Finset.sum_filter,show Finset.univ.filter (i < ·) = Finset.Ioi i by ext; simp,
    extra,Nat.le_div_iff_mul_le (by positivity),mul_comm,← mul_assoc]
  exact h
public def Readable (p:Pace L) (x:Vars L→ ℂ):Prop :=
  Reads p.D (extra p) (step (s:= 0) x)
theorem eventually_readable (hL:0 < L) :
    ∀ᶠ p in fast L,∃ x,Readable p x:= by
  obtain ⟨q,hq,hlo,hhi⟩:= Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ (L^2)) (by positivity)
  filter_upwards [eventually_tail L,eventually_dvd L hq.pos] with p ht hd
  let x:Vars L→ ℂ:= fun v => (K L 0:ℂ) ^ v.1.val
  refine ⟨x,Diagonal.interpolate hq ?_ _ ?_⟩
  · intro i
    refine ⟨p.D i / q,(Nat.mul_div_cancel' (hd i)).ge,?_⟩
    have h:2 * (p.D i / q) ≤ extra p i:= by
      rw [extra,Nat.le_div_iff_mul_le (by positivity),mul_right_comm]
      exact le_trans (Nat.mul_le_mul_right _ hlo.le) (Nat.mul_div_cancel' (hd i)).le
    have aux {a b c d:ℕ}:2*a ≤ c→ 4*b ≤ c→ c ≤ d→ a + 2*b ≤ min c d:= by omega
    exact aux h (ht i) (extra_le p i)
  · intro t ht
    have hq':q ≤ 2 ^ (3 * L^2):= by
      apply le_trans hhi
      rw [← pow_succ',← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by have:= pow_pos hL 2; omega)
    have h:t < K L 0 ^ r L:= lt_of_lt_of_le ht (le_trans (Nat.pow_le_pow_left hq' _) (by
      rw [← pow_mul,mul_right_comm]; exact K_lower hL 0))
    obtain ⟨z,hz⟩:= radix h
    exact ⟨fun i => ⟨(z i).val,by constructor <;> omega⟩,funext fun _ => by simp [step,x,hz]⟩
theorem push_weights {A B:Type} [Fintype A] [Fintype B] (f:A→ B) (w:A→ ℂ) :
    ∃ v:B→ ℂ,∀ t:B→ ℂ,∑ b,v b * t b = ∑ a,w a * t (f a):= by
  classical
  refine ⟨fun b => ∑ a,if f a = b then w a else 0,fun t => ?_⟩
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp
theorem Readable.simulate {p:Pace L} {x:Vars L→ ℂ}
    (h:Readable p x) (a e:Cells L→ Samples L→ ℕ)
    (he:∀ c i,e c i ≤ extra p i) :
    ∃ w:(scalarShape p 0).B→ ℂ,∀ u v,
      ∑ b,w b * scalarAt p 0 x ((),u,b,v) =
        ∏ c,∏ i,op 0 (a c i) (e c i) (v c i).val (u c i).val:= by
  choose g hg using fun c => Reads.expand_op h (fun _ => 0) (a c)
  let f (j:Cells L→ Offset L 0 × Monos (extra p)):(scalarShape p 0).B :=
    fun c => ((j c).1,fun i =>
      ⟨((j c).2 i).val,e c i,
        ((j c).2 i).isLt.le.trans (extra_le_growth ..),
        (he c i).trans (Nat.le_add_left ..)⟩)
  obtain ⟨w,hw⟩:= push_weights f (fun j => ∏ c,g c (j c))
  refine ⟨w,fun u v => ?_⟩
  rw [hw]
  rw [Finset.prod_congr rfl (fun c _ => hg c (e c) (fun i => (v c i).val) (u c)),Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]
  rfl
namespace ScalarCuts
public def s (L:ℕ):= m L ^ 2
public def k (L:ℕ):= 8 * s L * 2 ^ (L^2)
theorem s_pos (L:ℕ):0 < s L:= pow_pos (m_pos _) _
theorem k_pos (L:ℕ):0 < k L:= by have:= s_pos L; unfold k; positivity
public abbrev Blocks (L:ℕ):= Cells L→ Samples L→ Fin (k L)
public abbrev Inner (t:Samples L→ ℕ):= Cells L→ (i:Samples L)→ Fin (s L * t i)
public def cuts (t:Samples L→ ℕ):Cuts (Cells L × Samples L) (Blocks L) (Inner t) where
  s:= s L
  t a:= t a.2
  name b u:= (b u.1 u.2).val
  inner j u:= (j u.1 u.2).val
  name_inj _ _ h:= funext fun c => funext fun i => Fin.ext (congrFun h (c,i))
  inner_inj _ _ h:= funext fun c => funext fun i => Fin.ext (congrFun h (c,i))
  inner_lt j u:= (j u.1 u.2).isLt
public structure FitsLen (p:Pace L) (t:Samples L→ ℕ):Prop where
  len (i):p.D i = (k L + 1) * ((s L + 1) * t i)
variable {p:Pace L} {t:Samples L→ ℕ}
namespace FitsLen
variable (f:FitsLen p t)
include f
theorem pos (i):0 < t i :=
  Nat.pos_of_ne_zero fun he => (p.D_pos i).ne' (by rw [f.len,he,mul_zero,mul_zero])
theorem nonempty_part (i):Nonempty (Fin (s L * t i)) :=
  Fin.pos_iff_nonempty.mp (mul_pos (s_pos _) (f.pos _))
theorem input_lt (x:Blocks L × Inner t) (c:Cells L) (i:Samples L) :
    (cuts t).input x (c,i) < p.D i:= by
  rw [f.len]
  exact (Cut.input_lt (x.2 c i).isLt).trans_le
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (x.1 c i).isLt))
theorem output_lt (x:Blocks L × Inner t) (c:Cells L) (i:Samples L) :
    (cuts t).output x (c,i) < Dplus p i :=
  (Cut.preceding (x.2 c i).isLt).trans ((f.input_lt x c i).trans_le (D_le_Dplus ..))
theorem budget (i):Cut.budget (s L) (t i) ≤ extra p i:= by
  rw [extra,f.len,Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ = 4 * (s L + 1) * 2 ^ (L^2) * ((s L + 1) * t i):= by rw [Cut.budget]; ring
    _ ≤ k L * ((s L + 1) * t i):= by
      rw [k]
      gcongr 2
      have:= s_pos L; omega
    _ ≤ _:= by gcongr; omega
theorem coord_bit (i) :
    bits (Fin (p.D i)) ≤ bits (Fin (k L)) + (bits (Fin (s L*t i)) + 4 / (s L)):= by
  have h:s L + 1 ≤ k L :=
    le_trans (by have:= s_pos L; omega) (Nat.le_mul_of_pos_right (8 * s L) (by positivity))
  have:= Fin.pos_iff_nonempty.mp (k_pos L)
  have:= Fin.pos_iff_nonempty.mp (mul_pos (by omega:0 < s L + 2) (f.pos i))
  refine le_trans ?_ (add_le_add le_rfl (bits_block (s_pos L) (t i)))
  rw [← bits_prod]
  refine bits_compare_nat ?_
  simp only [Fintype.card_fin,Fintype.card_prod,f.len,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by linarith only [h])
theorem input_bits :
    bits (scalarShape p 0).A ≤ bits (Blocks L × Inner t) + 4:= by
  have:= f.nonempty_part
  have:= Fin.pos_iff_nonempty.mp (k_pos L)
  have:= fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  rw [bits_prod]
  simp only [Blocks,Inner,bits_pi]
  apply le_trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => f.coord_bit i)
  rw [add_assoc]
  simp only [Finset.sum_add_distrib]
  gcongr
  simp only [Finset.sum_const,Finset.card_univ,Cells,Samples,Fintype.card_fin,nsmul_eq_mul]
  rw [s,Nat.cast_pow]
  apply le_of_eq
  have:= m_pos L
  field_simp
end FitsLen
theorem output_bits (hr:Rounded p) (hl:lam L * (m L:ℝ)^2 ≤ 1) :
    bits (scalarShape p 0).C ≤ bits (scalarShape p 0).A + 2:= by
  have:= fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  have:= fun i => Fin.pos_iff_nonempty.mp (Dplus_pos p i)
  simp only [bits_pi]
  have h (i):= bits_compare_fin (a:= Dplus p i) (b:= p.D i) (lam_pos L).le
    (by rw [hr.Dplus_eq,mul_comm])
  apply le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => h i)
  simp only [Finset.sum_add_distrib]
  gcongr
  simp only [Finset.sum_const,Finset.card_univ,Cells,Samples,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hl]
theorem block_bits (L:ℕ) :
    bits (Blocks L) = (m L:ℝ)^2 * (3 + 2 * L + (L:ℝ)^2):= by
  have hk:k L = 2 ^ (3 + L*2 + L^2):= by rw [pow_add,pow_add,pow_mul]; rfl
  rw [Blocks,bits_on_fun,bits_on_fun,hk,bits_pow2]
  simp only [Cells,Samples,Fintype.card_fin]
  push_cast
  ring
theorem eventually_fee :
    ∀ᶠ L in atTop,catalystFee L (Blocks L) + 124 ≤ 0.60 * R L:= by
  filter_upwards [eventually_ge_atTop 100,tendsto_R.eventually_ge_atTop 10000,
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one)] with L hL hR hb
  have h:3 + 2 * L + (L:ℝ)^2 ≤ 1.03 * (L:ℝ)^2:= by
    have:(100:ℝ) ≤ L:= by exact_mod_cast hL
    nlinarith
  have h':bits (Blocks L) ≤ 1.03 * H L:= by
    rw [block_bits,H]
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    push_cast
    exact le_of_eq (by ring)
  have hr:(10000:ℝ) ≤ R L:= by exact_mod_cast hR
  unfold catalystFee
  linarith only [mul_le_mul_of_nonneg_left h' (bend_nonneg L),bend_mul_H L,hb,hr]
theorem FitsLen.starts (f:FitsLen p t)
    {x:Vars L→ ℂ} (hx:Readable p x) (hr:Rounded p)
    (hs:(2 * (Fintype.card (scalarShape p 0).A:ℝ))^4 ≤ Real.exp (p.light / 2))
    (hl:lam L * (m L:ℝ)^2 ≤ 1)
    (hf:catalystFee L (Blocks L) + 124 ≤ 0.60 * R L) :
    Starts L (scalarAt p 0 x) p.light (0.60 * R L):= by
  have:= f.nonempty_part
  have:= Fin.pos_iff_nonempty.mp (k_pos L)
  refine (cuts t).starts L () (fun a u => (a u.1 u.2).val) (fun c u => (c u.1 u.2).val)
    (fun x => ⟨fun c i => ⟨_,f.input_lt x c i⟩,rfl⟩)
    (fun x => ⟨fun c i => ⟨_,f.output_lt x c i⟩,rfl⟩)
    ?_ hs ?_
  · intro b j l e
    simp only [Fintype.prod_prod_type]
    exact hx.simulate _ _ fun c i =>
      (Nat.lt_succ_iff.mp (e (c,i)).isLt).trans (f.budget i)
  · have hw:bits (scalarShape p 0).W = 0:= Tensor.bits_subsingleton Unit
    rw [gather,hw]
    linarith only [f.input_bits,output_bits hr hl,hf]
end ScalarCuts
open ScalarCuts in
theorem scalar_starts :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,
      ∃ x,Starts L (scalarAt p 0 x) p.light (0.60 * R L):= by
  filter_upwards [eventually_gt_atTop 0,(lam_small 2).eventually (ge_mem_nhds zero_lt_one),
    eventually_fee] with L hL hl hf
  filter_upwards [eventually_readable hL,rounded L,
    eventually_dvd L (d:= (k L + 1) * (s L + 1)) (by positivity),
    (((Sublight.const 2).mul (scalar_A_sublight L 0)).pow 4).bound
      (by norm_num:(0:ℝ) < 1/2)] with p hx hr hd hs
  obtain ⟨x,hx⟩:= hx
  choose t ht using hd
  have f:FitsLen p t:= ⟨fun i => (ht i).trans (mul_assoc ..)⟩
  exact ⟨x,f.starts hx hr (hs.trans_eq (congrArg Real.exp (by ring))) hl hf⟩
end OAT.CurvePeriods.Seed
end
end
end

-- CurvePeriods.Seed.Trim
section
section
noncomputable section
namespace OAT.CurvePeriods.Seed
open Pace Shape Filter Topology
open MvPolynomial
open scoped OAT.MvPolynomialNorm
open OAT.Tensor (bits)
variable {L:ℕ}
namespace Trimming
public abbrev Indices (p:Pace L):= Cells L→ Monos p.D
public def charge (p:Pace L) (e:Indices p):ℝ :=
  ∑ c,∑ i,(p.w i:ℝ) * (e c i).val
public def Low (p:Pace L) (e:Indices p):Prop :=
  charge p e < lam L * p.N
variable (p:Pace L) (s:ℕ) (Hvy:Finset (Lane L))
  {T:Type} [CommRing T]
theorem charge_le (e:Indices p):charge p e ≤ (m L:ℝ)^2 * p.N:= by
  have h (c i):(p.w i:ℝ) * (e c i).val ≤ p.N:= by
    rw [← p.wD i]
    gcongr
    exact (e c i).isLt.le
  calc
    charge p e ≤ ∑ _:Cells L,∑ _:Samples L,(p.N:ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _ _
    _ = _:= by simp [Cells,Samples,sq,mul_assoc]
theorem Low.le_extra {p:Pace L} {e:Indices p} (h:Low p e) (hr:Rounded p) (c i) :
    (e c i).val ≤ extra p i:= by
  have lo:(p.w i:ℝ) * (e c i).val ≤ charge p e:= by
    unfold charge
    apply le_trans _ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ c))
    exact Finset.single_le_sum (f:= fun j => (p.w j:ℝ) * (e c j).val)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hw:= p.w_pos i
  rw [← Nat.cast_le (α:= ℝ),hr.extra_eq,
    ← mul_le_mul_iff_right₀ (by positivity:(0:ℝ) < p.w i),mul_left_comm _ (lam L),p.wD]
  exact lo.trans (le_of_lt h)
public def slicing (S:Finset (Lane L)) {s:ℕ} (x:Vars L→ T)
    (off:Offset L s) (i:Samples L):T :=
  ∑ l ∈ S,((off l).val:T) * x (l,i)
public def lightFactor (x:Vars L→ T) (co:CellOps p s) (i:Samples L) (t:ℕ):T :=
  pascal (slicing Hvyᶜ x co.1 i) (co.2 i).deriv ((co.2 i).deriv + t)
public def termAt (x:Vars L→ T) (e:Indices p) (z:(scalarShape p s).Idx):T :=
  let co:= z.2.2.1
  ∏ c,∏ i,lightFactor p s Hvy x (co c) i (e c i).val *
    op (slicing Hvy x (co c).1 i)
      (((co c).2 i).deriv + (e c i).val) ((co c).2 i).mul
      (z.2.2.2 c i).val (z.2.1 c i).val
theorem scalar_expand (x:Vars L→ T) (z:(scalarShape p s).Idx) :
    scalarAt p s x z = ∑ e,termAt p s Hvy x e z:= by
  have hs (off:Offset L s) (i):step x off i = slicing Hvy x off i + slicing Hvyᶜ x off i :=
    (Finset.sum_add_sum_compl ..).symm
  simp only [scalarAt,hs,op_add _ _ _ _ _ _ (Fin.isLt _),
    ← Fin.sum_univ_eq_sum_range,Fintype.prod_sum]
  simp only [termAt,lightFactor,pascal,Nat.add_sub_cancel_left]
public abbrev lowSet (p:Pace L):= {e // Low p e}
open Classical in
public def trimAt (x:Vars L→ T) (z:(scalarShape p s).Idx):T :=
  ∑ e:lowSet p,termAt p s Hvy x e.val z
theorem map_trimAt {S:Type} [CommRing S] (f:T →+* S) (x:Vars L→ T) (z) :
    f (trimAt p s Hvy x z) = trimAt p s Hvy (f ∘ x) z:= by
  simp [trimAt,termAt,lightFactor,slicing,map_op,map_pascal]
public def trim:(scalarShape p s).Idx→ MvPolynomial (Vars L) ℂ :=
  trimAt p s Hvy X
theorem trim_integer (z) :
    trim p s Hvy z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range:= by
  refine ⟨trimAt p s Hvy X z,?_⟩
  rw [map_trimAt]
  simp [Function.comp_def,trim]
theorem eval_trim (x:Vars L→ ℂ) (z) :
    eval x (trim p s Hvy z) = trimAt p s Hvy x z:= by
  rw [trim,map_trimAt]
  simp [Function.comp_def]
public def wt (v:Vars L):ℝ:= if v.1 ∈ Hvyᶜ then p.w v.2 else 0
public def lightMass (d:Vars L →₀ ℕ):ℝ :=
  ∑ l ∈ Hvyᶜ,∑ i,(p.w i:ℝ) * d (l,i)
private theorem wt_mass (d:Vars L →₀ ℕ) :
    Finsupp.weight (wt p Hvy) d = lightMass p Hvy d:= by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type]
  simp only [wt,nsmul_eq_mul,mul_ite,mul_zero,mul_comm _ ((p.w _:ℝ)),
    ← Finset.ite_sum_zero,← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
private theorem slicing_homog (S:Finset (Lane L)) (off:Offset L s) (i) (r:ℝ)
    (hw:∀ l ∈ S,wt p Hvy (l,i) = r) :
    IsWeightedHomogeneous (R:= ℂ) (wt p Hvy) (slicing S X off i) r:= by
  apply IsWeightedHomogeneous.sum
  intro l hl
  rw [← hw l hl,← map_intCast (MvPolynomial.C (R:= ℂ))]
  exact (isWeightedHomogeneous_X ..).C_mul _
private theorem light_homog (co:CellOps p s) (i t) :
    IsWeightedHomogeneous (R:= ℂ) (wt p Hvy) (lightFactor p s Hvy X co i t)
      ((p.w i:ℝ)*t):= by
  rw [lightFactor,pascal,Nat.add_sub_cancel_left,
    ← map_natCast (MvPolynomial.C (R:= ℂ)),
    mul_comm (p.w i:ℝ),← nsmul_eq_mul]
  apply IsWeightedHomogeneous.C_mul
  refine (slicing_homog p s Hvy Hvyᶜ _ i (p.w i) ?_).pow _
  exact fun _ h => if_pos h
private theorem heavy_homog (off:Offset L s) (i a b k j) :
    IsWeightedHomogeneous (R:= ℂ) (wt p Hvy) (op (slicing Hvy X off i) a b k j) 0:= by
  have h:= slicing_homog p s Hvy Hvy off i 0
    (fun _ h => if_neg (fun hn => Finset.mem_compl.mp hn h))
  rw [op]; split
  · rw [← map_natCast (MvPolynomial.C (R:= ℂ))]
    apply IsWeightedHomogeneous.C_mul
    rw [pascal,← map_natCast (MvPolynomial.C (R:= ℂ))]
    apply IsWeightedHomogeneous.C_mul
    simpa only [smul_zero] using h.pow (j - (k-b+a))
  · exact isWeightedHomogeneous_zero ..
private theorem term_homog (e z) :
    IsWeightedHomogeneous (R:= ℂ) (wt p Hvy) (termAt p s Hvy X e z) (charge p e):= by
  refine IsWeightedHomogeneous.prod _ _ _ (fun c _ =>
    IsWeightedHomogeneous.prod _ _ _ (fun i _ => ?_))
  rw [← add_zero ((p.w i:ℝ) * _)]
  exact (light_homog ..).mul (heavy_homog ..)
theorem mass_eq (e z d)
    (hd:coeff d (termAt (T:= MvPolynomial _ ℂ) p s Hvy X e z) ≠ 0) :
    lightMass p Hvy d = charge p e :=
  (wt_mass ..).symm.trans (term_homog _ _ _ _ _ hd)
theorem coeff_trim (d z) :
    coeff d (trim p s Hvy z) = if lightMass p Hvy d < lam L * p.N
      then coeff d (scalar p s z) else 0:= by
  classical
  rw [trim,trimAt,coeff_sum_apply]
  split
  next h =>
    rw [scalar,scalar_expand p s Hvy,coeff_sum_apply,
      ← Fintype.sum_subtype_add_sum_subtype (Low p)]
    refine (add_eq_left.mpr (Finset.sum_eq_zero ?_)).symm
    intro e _
    by_contra hn
    rw [mass_eq _ _ _ _ _ _ hn] at h
    exact e.property h
  next h =>
    refine Finset.sum_eq_zero fun e _ => ?_
    by_contra hn
    rw [mass_eq _ _ _ _ _ _ hn] at h
    exact h e.property
theorem trim_difference (z d)
    (hd:d ∈ (scalar p s z - trim p s Hvy z).support) :
    lam L * p.N ≤ ∑ l ∈ Hvyᶜ,∑ i,(p.w i:ℝ) * d (l,i):= by
  rw [mem_support_iff] at hd
  change coeff d (scalar p s z - trim p s Hvy z) ≠ 0 at hd
  rw [coeff_sub_apply,coeff_trim] at hd
  exact le_of_not_gt fun h => hd (by rw [lightMass,if_pos h,sub_self])
theorem mass_scalar (z d) (hd:d ∈ (scalar p s z).support) :
    ∑ l,∑ i,(p.w i:ℝ) * d (l,i) ≤ (m L:ℝ)^2 * p.N:= by
  rw [scalar,scalar_expand p s ∅,mem_support_iff,coeff_sum] at hd
  obtain ⟨e,-,he⟩:= Finset.exists_ne_zero_of_sum_ne_zero hd
  simpa [lightMass] using (mass_eq _ _ _ _ _ _ he).le.trans (charge_le p e)
theorem trim_controlled (h:Controlled p (scalar p s)) :
    Controlled p (trim p s Hvy) where
  norm z:= by
    refine le_trans (norm_le_of_coeff_le ?_) (h.norm z)
    intro d
    rw [coeff_trim]; split
    · exact le_rfl
    · simp
  integer:= trim_integer p s Hvy
  mass z d hd:= by
    apply h.mass
    rw [mem_support_iff] at hd ⊢
    change coeff d (trim p s Hvy z) ≠ 0 at hd
    change coeff d (scalar p s z) ≠ 0
    rw [coeff_trim] at hd
    split at hd
    · exact hd
    · contradiction
theorem scalar_integer (z) :
    scalar p s z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range:= by
  exact ⟨scalarAt p s X z,by simp [map_scalarAt,Function.comp_def,scalar]⟩
theorem eventually_scalar (L:ℕ) :
    ∀ᶠ p in fast L,∀ s ≤ depth L,
      (Fintype.card (scalarShape p s).Idx:ℝ) ≤ Real.exp p.light ∧
      Controlled p (scalar p s):= by
  change ∀ᶠ p in fast L,∀ s ∈ Set.Iic (depth L),_
  rw [eventually_all_finite (Set.finite_Iic _)]
  intro s _
  filter_upwards [(scalar_sublight L s).bound_one,
    (scalarHeight_sublight L s 1).bound_one] with p hc hh
  exact ⟨hc,{
    norm z:= le_trans (norm_scalarAt p (by simp [norm_X]) s z) hh
    integer:= scalar_integer p s
    mass:= mass_scalar p s
  }⟩
public abbrev HeavyOps :=
  Offset L s × (∀ i,Orders (3 * extra p i) (extra p i))
public abbrev cell:Shape where
  W:= Unit
  A:= Monos p.D
  B:= HeavyOps p s
  C:= Monos (Dplus p)
public def cellTensor (x:Vars L→ ℂ) (z:(cell p s).Idx):ℂ :=
  let b:= z.2.2.1
  ∏ i,op (slicing Hvy x b.1 i) (b.2 i).deriv (b.2 i).mul
    (z.2.2.2 i).val (z.2.1 i).val
public def cells (x:Vars L→ ℂ) :=
  tpi (fun _:Cells L => cellTensor p s Hvy x)
theorem res_trim (x:Vars L→ ℂ)
    (hr:Rounded p) (hg:∀ i,growth p s i ≤ 2 * extra p i) :
    Res (cells p s Hvy x) (eval x ∘ trim p s Hvy):= by
  classical
  let b (co:(scalarShape p s).B) (e:lowSet p) (c:Cells L):HeavyOps p s :=
    ((co c).1,fun i =>
      ⟨((co c).2 i).deriv + (e.val c i).val,((co c).2 i).mul,
        (Nat.add_le_add (((co c).2 i).deriv_le.trans (hg i))
          (e.property.le_extra hr c i)).trans (by omega),
        ((co c).2 i).mul_le.trans (by omega)⟩)
  let w (co:(scalarShape p s).B) (e:lowSet p) :=
    ∏ c,∏ i,lightFactor p s Hvy x (co c) i (e.val c i).val
  choose v hv using fun co => push_weights (b co) (w co)
  refine res_combine_B (fun _ _ => ()) id v id fun z => ?_
  rw [Function.comp_apply,eval_trim,trimAt,hv]
  simp only [termAt,Finset.prod_mul_distrib]
  rfl
theorem price_trim_of_cell (x:Vars L→ ℂ)
    (hr:Rounded p) (hg:∀ i,growth p s i ≤ 2 * extra p i)
    {cost:ℝ} (h:Price L (cellTensor p s Hvy x) cost) :
    Price L (eval x ∘ trim p s Hvy) (m L * cost):= by
  apply Price.res _ (res_trim p s Hvy x hr hg)
  have h':= Price.pi (fun _:Cells L => h)
  simp only [Finset.sum_const,Finset.card_univ,Cells,Fintype.card_fin,nsmul_eq_mul] at h'
  exact h'
theorem packet_decoder {I S:Type} [Fintype I] [DecidableEq I] [Fintype S]
    {D J:I→ ℕ} {ctr:S→ I→ ℂ} (h:Reads D J ctr) (U:I→ ℕ) :
    ∃ dec:Monos D→ S→ Monos U→ ℂ,
      ∀ (f:Monos D→ ℂ) (pkt:S→ Monos U→ ℂ),
        (∀ s (j:Monos J),boxJet (ctr s) (inds j) f = boxJet (ctr s) (inds j) (pkt s)) →
        ∀ z,f z = ∑ s,∑ u,dec z s u * pkt s u:= by
  obtain ⟨dec,hd⟩:= h.decoder
  refine ⟨fun z s u => ∑ j,dec z (s,j) * jetRow (ctr s) (inds j) u,fun f pkt hp z => ?_⟩
  calc
    f z = ∑ w,dec z w * boxJet (ctr w.1) (inds w.2) f:= by
      simp only [boxJet,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul,hd]
    _ = _:= by
      rw [Fintype.sum_prod_type]
      simp only [hp]
      simp only [boxJet,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
variable (J:Samples L→ ℕ)
public def shortA (i:Samples L):= J i + 3 * extra p i
public def shortC (i:Samples L):= shortA p J i + extra p i
public def short_enc (a:Monos p.D) (w:Samples L→ ℂ)
    (u:Monos (shortA p J)):ℂ :=
  ∏ i,packetCode (shortA p J i) (w i) (a i).val (u i).val
public def short_mid (x:Vars L→ ℂ) (b:HeavyOps p s)
    (k:Monos (shortC p J)) (u:Monos (shortA p J)):ℂ :=
  ∏ i,op (slicing Hvy x b.1 i) (b.2 i).deriv (b.2 i).mul (k i).val (u i).val
theorem short_packet (x:Vars L→ ℂ) (a:Monos p.D) (b:HeavyOps p s)
    (v:Samples L→ ℂ) (j:Monos J) :
    boxJet v (inds j) (fun c => cellTensor p s Hvy x ((),a,b,c)) =
    boxJet v (inds j) (fun k =>
      ∑ u,short_mid p s Hvy J x b k u * short_enc p J a (v + slicing Hvy x b.1) u):= by
  have bound (i):inds j i + (b.2 i).deriv < shortA p J i :=
    Nat.add_lt_add_of_lt_of_le (j i).isLt (b.2 i).deriv_le
  have pkt:= Finset.prod_congr (rfl:Finset.univ = _) fun i _ =>
    packet (v i) (slicing Hvy x b.1 i) (b.2 i).mul_le (bound i) (a i)
  simp only [Fintype.prod_sum,Finset.prod_mul_distrib] at pkt
  exact pkt
public def cellCost (Pass From To:Type):ℝ :=
  bits (From × Monos (shortA p J)) + 20 * bits (To × Monos (shortC p J)) +
    (21 - angleBudget L) * bits Pass
theorem cell_price {Pass From To:Type} [Fintype Pass] [Fintype From] [Fintype To]
    (x:Vars L→ ℂ)
    (fromCtr:Pass × From→ Samples L→ ℂ)
    (toCtr:Pass × To→ Samples L→ ℂ)
    (get:Offset L s→ To→ From)
    (h:Reads (Dplus p) J toCtr)
    (hg:∀ z i t,fromCtr (i,get z t) = toCtr (i,t) + slicing Hvy x z) :
    Price L (cellTensor p s Hvy x) (cellCost p J Pass From To):= by
  classical
  obtain ⟨dec,hd⟩:= packet_decoder h (shortC p J)
  unfold cellCost
  refine price_bypass L (fun c i y => dec c (i,y.1) y.2)
    (fun b y u => if get b.1 y.1 = u.1 then short_mid p s Hvy J x b y.2 u.2 else 0)
    (fun a i u => short_enc p J a (fromCtr (i,u.1)) u.2) ?_
  rintro ⟨⟨⟩,a,b,c⟩
  have key:= hd _ _ (fun r j => short_packet p s Hvy J x a b (toCtr r) j) c
  rw [key]
  simp [Fintype.sum_prod_type,ite_mul,hg]
theorem price_of_nhds {σ:Type} {A:Shape} {t:A.Idx→ MvPolynomial σ ℂ}
    {x:σ→ ℂ} {cost:ℝ} (h:∀ᶠ y in 𝓝 x,Price L (eval y ∘ t) cost)
    (y:σ→ ℂ):Price L (eval y ∘ t) cost:= by
  rw [nhds_pi] at h
  obtain ⟨_,s,hs,hp⟩:= Filter.mem_pi'.mp h
  exact Tensor.TP.of_mem_zcl (A:= {u | Price L u cost}) (fun _ h => h)
    (mem_zcl_of_grid t s (fun i => infinite_of_mem_nhds _ (hs i))
      (fun _ h => hp (fun i _ => h i)) y)
variable (P B:ℕ)
public abbrev Destination:= ↥Hvy→ Fin B
public abbrev Source:= ↥Hvy→ Fin (B + 2 * K L s)
public def toCtr (x:Vars L→ ℂ) (r:Fin P × Destination Hvy B) (i:Samples L):ℂ :=
  r.1.val * (B:ℂ) ^ Hvy.card + ∑ l:↥Hvy,(r.2 l).val * x (l.val,i)
public def fromCtr (x:Vars L→ ℂ) (r:Fin P × Source s Hvy B) (i:Samples L):ℂ :=
  r.1.val * (B:ℂ) ^ Hvy.card + ∑ l:↥Hvy,((r.2 l).val - (K L s:ℂ)) * x (l.val,i)
theorem ctr_shift :
    ∃ get:Offset L s→ Destination Hvy B→ Source s Hvy B,
      ∀ x z a d,
        fromCtr s Hvy P B x (a,get z d) = toCtr Hvy P B x (a,d) + slicing Hvy x z:= by
  let get:Offset L s→ Destination Hvy B→ Source s Hvy B :=
    fun z d l => ⟨(d l).val + (K L s + (z l).val:ℤ).toNat,by
      have hb:= (z l).property.2; omega⟩
  refine ⟨get,fun x z a d => funext fun i => ?_⟩
  have eq (l:↥Hvy):(get z d l).val - (K L s:ℂ) = (d l).val + ((z l).val:ℂ):= by
    have h:((get z d l).val:ℤ) - K L s = (d l).val + (z l).val:= by
      have hb:= (z l).property.1
      dsimp [get]
      omega
    exact_mod_cast h
  simp only [fromCtr,Pi.add_apply,toCtr,eq,add_mul,Finset.sum_add_distrib,add_assoc]
  rw [slicing,← Finset.sum_attach Hvy]
  rfl
theorem ctr_rich (hB:0 < B) :
    ∃ x,∀ t:ℕ,t < P * B^Hvy.card →
      ∃ r,toCtr Hvy P B x r = fun _ => (t:ℂ):= by
  let e:↥Hvy ≃ Fin Hvy.card:= Fintype.equivOfCardEq (by simp)
  let x (v:Vars L):ℂ:= if h:v.1 ∈ Hvy then (B:ℂ)^(e ⟨v.1,h⟩).val else 0
  refine ⟨x,fun t ht => ?_⟩
  obtain ⟨z,hz⟩:= radix (Nat.mod_lt t (pow_pos hB Hvy.card))
  refine ⟨(⟨_,(Nat.div_lt_iff_lt_mul (pow_pos hB Hvy.card)).mpr ht⟩,z ∘ e),funext fun i => ?_⟩
  rw [← e.sum_comp] at hz
  simp only [toCtr,Function.comp_apply,x,dif_pos (Subtype.property _),Subtype.coe_eta]
  rw [← hz]
  exact_mod_cast Nat.div_add_mod' t (B^Hvy.card)
public def cost:ℝ :=
  m L * cellCost p J (Fin P) (Source s Hvy B) (Destination Hvy B)
theorem price_trim
    (hr:Rounded p) (hg:∀ i,growth p s i ≤ 2 * extra p i)
    (hB:0 < B) {q:ℕ} (hq:q.Prime)
    (hj:Diagonal.Room q (Dplus p) J)
    (hPB:q ^ m L ≤ P * B ^ Hvy.card) (x:Vars L→ ℂ) :
    Price L (eval x ∘ trim p s Hvy) (cost p s Hvy J P B):= by
  obtain ⟨get,hget⟩:= ctr_shift s Hvy P B
  obtain ⟨y,hy⟩:= ctr_rich Hvy P B hB
  have h:= Diagonal.interpolate hq hj (toCtr Hvy P B y)
    (fun t ht => hy t (ht.trans_le hPB))
  have hc:Continuous (toCtr Hvy P B):= by unfold toCtr; fun_prop
  refine price_of_nhds (x:= y) ?_ x
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((isOpen_reads _ _).mem_nhds h)] with z hz
  exact price_trim_of_cell p s Hvy z hr hg
    (cell_price p s Hvy J z _ _ get hz (hget z))
end Trimming
namespace Finish
open Trimming
public structure Plan (p:Pace L) (q h:ℕ):Prop where
  qp:q.Prime
  high:0.95 * (L:ℝ)^2 ≤ bits (Fin q)
  low:q * lam L ≤ 1 / (m L:ℝ)^2
  steps:∀ s ≤ depth L,K L s * (m L)^2 ≤ q^h
  reserve:20 * (h * L^3) ≤ m L
  cubic:L^3 ≤ m L
  rounded:Rounded p
  hg:∀ s ≤ depth L,∀ i,growth p s i ≤ 2 * extra p i
  tail:∀ i,4 * (∑ j,if i < j then p.D j else 0) ≤ extra p i
  half:lam L ≤ 1/2
  dvd:∀ i,q ∣ p.D i
  angle:bend L ≤ 1
  room:10000 ≤ R L
theorem choose_q (hL:100 ≤ L) :
    ∃ q:ℕ,q.Prime ∧ m L ≤ q ∧ 0.95 * (L:ℝ)^2 ≤ bits (Fin q) ∧
      q * lam L ≤ 1 / (m L:ℝ)^2:= by
  let E:= L^2 - (1 + L*2)
  obtain ⟨q,hq,qlo,qhi⟩:= Nat.exists_prime_lt_and_le_two_mul (2^E) (by positivity)
  have hE:E + (1 + L*2) = L^2:= Nat.sub_add_cancel (by nlinarith)
  refine ⟨q,hq,(Nat.pow_le_pow_right (by decide) (show L ≤ E by nlinarith)).trans qlo.le,?_,?_⟩
  · apply le_trans _ (bits_compare_nat (X:= Fin (2^E)) (by simpa using qlo.le))
    rw [bits_pow2]
    have hE':(E:ℝ) + (1+L*2) = (L:ℝ)^2:= by exact_mod_cast hE
    nlinarith [show (100:ℝ) ≤ L by exact_mod_cast hL]
  · rw [lam,m,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,← hE,← add_assoc,
      pow_add,pow_succ']
    gcongr
    exact_mod_cast qhi
theorem choose_h :
    ∀ᶠ L in atTop,∃ h:ℕ,
      20 * (h * L^3) ≤ m L ∧ ∀ s ≤ depth L,K L s * (m L)^2 ≤ (m L)^h:= by
  filter_upwards [Kbits_upper,pow_le_m_nat 4 3,eventually_ge_atTop 100] with L hk hm hL
  let b:= Kbits L (depth L)
  have hb:b * L^3 ≤ 4 * m L:= by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega:0 < L) 2)
    rw [mul_assoc b,← pow_add]
    exact hk _ le_rfl
  refine ⟨b/L+3,?_,fun s hs => ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega:0 < L)
    linarith only [hb,hm,Nat.mul_le_mul_right (L^3) (Nat.div_mul_le_self b L),
      Nat.mul_le_mul_left (m L) hL]
  · refine le_trans (Nat.mul_le_mul_right _ (K_mono L hs)) ?_
    rw [K_eq,m,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (show b + L*2 ≤ _ by
      linarith only [Nat.lt_div_mul_add (a:= b) (by omega:0 < L)])
theorem eventually_plan :
    ∀ᶠ L in atTop,∀ᶠ p in fast L,∃ q h,Plan p q h:= by
  filter_upwards [eventually_ge_atTop 100,choose_h,pow_le_m_nat 3 1,
    eventually_growth,tendsto_lam.eventually (ge_mem_nhds (by norm_num:(0:ℝ) < 1/2)),
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one),tendsto_R.eventually_ge_atTop 10000]
    with L hL hopt cubic growth half angle room
  obtain ⟨q,hq,mq,high,low⟩:= choose_q hL
  obtain ⟨h,reserve,steps⟩:= hopt
  filter_upwards [growth,rounded L,eventually_tail L,eventually_dvd L hq.pos]
    with p hg hr ht hd
  exact ⟨q,h,hq,high,low,fun s hs => (steps s hs).trans (Nat.pow_le_pow_left mq _),
    reserve,by simpa using cubic,hr,hg,ht,half,hd,angle,room⟩
public def jet (p:Pace L) (q:ℕ) (i:Samples L) :=
  p.D i / q + 2 * extra p i
public def slots (h:ℕ) (V:Finset (Lane L)) :=
  m L - h * V.card
namespace Plan
variable {p:Pace L} {q h:ℕ} (pl:Plan p q h)
include pl
theorem jetRoom:Diagonal.Room q (Dplus p) (jet p q):= by
  intro i
  refine ⟨p.D i / q + extra p i,?_,?_⟩
  · rw [mul_add,Nat.mul_div_cancel' (pl.dvd i)]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pl.qp.pos) _
  have ht:2 * (∑ j,if i < j then Dplus p j else 0) ≤ extra p i:= by
    refine le_trans ?_ (pl.tail i)
    rw [show 4 = 2 * 2 by rfl,mul_assoc,Finset.mul_sum (a:= 2) (f:= fun j => if i < j then p.D j else 0)]
    gcongr with j
    split
    · exact Dplus_le ..
    · simp
  apply le_trans (Nat.add_le_add_left ht _)
  rw [jet,two_mul,add_assoc]
  refine le_min le_rfl ?_
  have hd:= (Nat.mul_le_mul_right _ pl.qp.two_le).trans (Nat.mul_div_cancel' (pl.dvd i)).le
  have he:2 * extra p i ≤ p.D i:= by
    rw [← Nat.cast_le (α:= ℝ),Nat.cast_mul,Nat.cast_ofNat,pl.rounded.extra_eq]
    linarith only [mul_le_mul_of_nonneg_right pl.half (Nat.cast_nonneg (α:= ℝ) (p.D i))]
  rw [Dplus]
  omega
theorem short_ne (i) :
    Nonempty (Fin (shortA p (jet p q) i)) ∧ Nonempty (Fin (shortC p (jet p q) i)):= by
  have h:0 < p.D i / q:= Nat.pos_of_ne_zero fun he =>
    (p.D_pos i).ne' (by rw [← Nat.mul_div_cancel' (pl.dvd i),he,mul_zero])
  rw [← Fin.pos_iff_nonempty,← Fin.pos_iff_nonempty,shortC,shortA,jet]
  omega
theorem packet_bit (i) :
    bits (Fin q) + bits (Fin (shortC p (jet p q) i)) ≤
      bits (Fin (p.D i)) + 2 * (6 / (m L:ℝ)^2):= by
  have:= Fin.pos_iff_nonempty.mp pl.qp.pos
  have:= (pl.short_ne i).2
  rw [← Tensor.bits_prod]
  apply bits_compare (by positivity)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  have he:q * shortC p (jet p q) i = p.D i + 6 * q * extra p i:= by
    rw [shortC,shortA,jet]
    linear_combination Nat.mul_div_cancel' (pl.dvd i)
  rw [he]
  push_cast
  rw [pl.rounded.extra_eq]
  linear_combination 6 * mul_le_mul_of_nonneg_right pl.low (Nat.cast_nonneg (α:= ℝ) (p.D i))
theorem packet_bits :
    m L * bits (Fin q) + bits (Monos (shortC p (jet p q))) ≤
      bits (Monos p.D) + 12 / m L:= by
  have:= fun i => (pl.short_ne i).2
  have:= fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  have hm:= m_pos L
  have he:12 / (m L:ℝ) = m L * (2 * (6 / (m L:ℝ)^2)):= by field_simp; ring
  have h:= Finset.sum_le_sum (s:= Finset.univ) (fun i _ => pl.packet_bit i)
  rw [Tensor.bits_pi,Tensor.bits_pi,he]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Samples,Fintype.card_fin,nsmul_eq_mul] using h
omit pl in
theorem bits_monos {n n':Samples L→ ℕ} (hn:∀ i,n i ≤ n' i) :
    bits (Monos n) ≤ bits (Monos n'):= by
  apply bits_compare_nat
  simp only [Monos,Fintype.card_pi,Fintype.card_fin]
  gcongr
  exact hn _
variable {V:Finset (Lane L)} (hv:V.card ≤ L^3)
include hv
theorem spare:20 * (h * V.card) ≤ m L:= le_trans (by gcongr) pl.reserve
theorem count:q ^ slots h V * (q^h)^V.card = q ^ m L:= by
  rw [← pow_mul,← pow_add,slots,Nat.sub_add_cancel (by have:= pl.spare hv; omega)]
theorem pass_plus_dest :
    bits (Fin (q ^ slots h V)) + bits (Destination V (q^h)) = m L * bits (Fin q):= by
  have hp:= pl.qp.pos
  have:= Fin.pos_iff_nonempty.mp (pow_pos hp h)
  have:= Fin.pos_iff_nonempty.mp (pow_pos hp (slots h V))
  rw [← Tensor.bits_prod,Tensor.bits_eq,Tensor.bits_eq]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_coe,pl.count hv,Nat.cast_pow,Real.logb_pow,Fintype.card_fin]
theorem saved :
    0.90 * R L ≤ (m L:ℝ) * angleBudget L * bits (Fin (q ^ slots h V)):= by
  have hs:0.95 * m L ≤ (slots h V:ℝ):= by
    have h':19 * (m L:ℝ) ≤ 20 * slots h V:= by
      exact_mod_cast (show 19 * m L ≤ 20 * slots h V by
        unfold slots; have:= pl.spare hv; omega)
    linarith
  have he:bits (Fin (q ^ slots h V)) = slots h V * bits (Fin q):= by
    simp [Tensor.bits_eq,Real.logb_pow]
  rw [he,angleBudget,min_eq_left pl.angle]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hs pl.high (by positivity)
    (by positivity)) (mul_nonneg (by positivity) (bend_nonneg L)))
  have br:= bend_mul_H L
  simp only [H,Nat.cast_mul,Nat.cast_pow] at br
  linarith only [br,Nat.cast_nonneg (α:= ℝ) (R L)]
theorem source_bits {s} (hs:s ≤ depth L) :
    bits (Source s V (q^h)) ≤ bits (Destination V (q^h)) + 4 / m L:= by
  have hm:= m_pos L
  rw [Source,Destination,bits_on_fun,bits_on_fun,Fintype.card_coe]
  have cmp:bits (Fin (q^h + 2 * K L s)) ≤ bits (Fin (q^h)) + 2 * (2 / (m L:ℝ)^2):= by
    refine bits_compare_fin (by positivity) ?_
    rw [Nat.cast_add,mul_add,mul_one,add_le_add_iff_left,← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    exact_mod_cast (show 2 * K L s * m L ^ 2 ≤ q ^ h * 2 by
      rw [mul_assoc,mul_comm (q^h)]
      exact Nat.mul_le_mul_left _ (pl.steps s hs))
  apply le_trans (mul_le_mul_of_nonneg_left cmp (by positivity))
  rw [mul_add]
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv.trans pl.cubic))
    (by positivity)) ?_
  apply le_of_eq
  field_simp
  norm_num
omit pl hv in
theorem scalar_gather (p:Pace L) (s:ℕ) :
    (scalarShape p s).gather =
      m L * (bits (Monos p.D) + 20 * bits (Monos (Dplus p))):= by
  rw [gather,scalarShape]
  dsimp only
  rw [Tensor.bits_subsingleton,bits_on_fun,bits_on_fun]
  simp only [Cells,Fintype.card_fin,Monos]
  ring
theorem cost_paid {s} (hs:s ≤ depth L) :
    cost p s V (jet p q) (q ^ slots h V) (q^h) ≤ (scalarShape p s).gather - 0.85 * R L:= by
  have hp:= pl.qp.pos
  have:= Fin.pos_iff_nonempty.mp (pow_pos hp h)
  have:= Fin.pos_iff_nonempty.mp (show 0 < q^h + 2 * K L s by positivity)
  have:= fun i => (pl.short_ne i).1
  have:= fun i => (pl.short_ne i).2
  have bound :
      cellCost p (jet p q) (Fin (q ^ slots h V)) (Source s V (q^h)) (Destination V (q^h)) ≤
        bits (Monos p.D) + 20 * bits (Monos (Dplus p)) +
        (4 / m L + 21 * (12 / m L)) - angleBudget L * bits (Fin (q ^ slots h V)):= by
    have sh:bits (Monos (shortA p (jet p q))) ≤ bits (Monos (shortC p (jet p q))) :=
      bits_monos (fun _ => Nat.le_add_right ..)
    rw [cellCost,Tensor.bits_prod,Tensor.bits_prod]
    linarith only [sh,bits_monos (D_le_Dplus p),pl.packet_bits,pl.pass_plus_dest hv,
      pl.source_bits hv hs]
  rw [cost,scalar_gather]
  apply le_trans (mul_le_mul_of_nonneg_left bound (by positivity))
  have hm:= m_pos L
  have mul:(m L:ℝ) * (4 / m L + 21 * (12 / m L)) = 256:= by
    field_simp
    ring
  have hr:(10000:ℝ) ≤ R L:= by exact_mod_cast pl.room
  linarith only [pl.saved hv,mul,hr]
theorem finish {s} (hs:s ≤ depth L) (x) :
    Price L (eval x ∘ trim p s V) ((scalarShape p s).gather - 0.85 * R L) :=
  (price_trim p s V (jet p q) _ (q^h)
    pl.rounded (pl.hg s hs) (pow_pos pl.qp.pos _) pl.qp pl.jetRoom
    (pl.count hv).ge x).mono (pl.cost_paid hv hs)
end Plan
end Finish
open Trimming in
theorem Results.assemblyStep:Results where
  works d _:= by
    filter_upwards [bundle_starts d,scalar_starts,Finish.eventually_plan] with L hb hs hp
    filter_upwards [bundle_passive d L,hb,eventually_scalar L,hs,hp] with p b bstart c st plan
    obtain ⟨q,h,pl⟩:= plan
    obtain ⟨x,hx⟩:= st
    exact {
      bundle:= b
      bundleStart:= bstart
      card s hs:= (c s hs).1
      controlled s hs:= (c s hs).2
      scalarStart:= ⟨x,by simpa only [Function.comp_def,eval_scalar]⟩
      finish s hs v hv :=
        ⟨_,trim_controlled p s v (c s hs).2,trim_difference p s v,pl.finish hv hs⟩
    }
end OAT.CurvePeriods.Seed
end
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  exact OAT.CurvePeriods.Seed.Results.assemblyStep
