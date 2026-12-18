import OMAStatements.S_mo_202339

namespace HX
abbrev K := ZMod 2
abbrev L := Fin 5
abbrev W := List L
abbrev P := List W
abbrev Rule := W × P

def word {M : Type} [Monoid M] (g : L → M) : W → M
  | [] => 1
  | h::t => g h * word g t

def lin {A ι : Type} [AddMonoid A] (f : ι → A) : List ι → A
  | [] => 0
  | h::t => f h + lin f t
lemma lin_map {A ι κ : Type} [AddMonoid A] (f : κ → A) (g : ι → κ) (xs : List ι) : lin f (xs.map g) = lin (fun i => f (g i)) xs := by induction xs <;> simp_all [lin]
lemma lin_append {A ι : Type} [AddMonoid A] (f : ι → A) (u v : List ι) : lin f (u++v) = lin f u + lin f v := by induction u <;> simp_all [lin, add_assoc]
lemma map_lin {A B ι F : Type} [AddMonoid A] [AddMonoid B] [FunLike F A B] [AddMonoidHomClass F A B] (h : F) (f : ι → A) (p : List ι) : h (lin f p) = lin (fun t => h (f t)) p := by induction p <;> simp_all [lin]
lemma map_word {A B F : Type} [Monoid A] [Monoid B] [FunLike F A B] [MonoidHomClass F A B] (h : F) (f : L → A) (w : W) : h (word f w) = word (fun t => h (f t)) w := by induction w <;> simp_all [word]
lemma word_append {A : Type} [Monoid A] (f : L → A) (u v : W) : word f (u++v) = word f u * word f v := by induction u <;> simp_all [word, mul_assoc]
lemma word_rep {A : Type} [Monoid A] (f : L → A) (n : ℕ) (i : L) : word f (List.replicate n i) = f i ^ n := by induction n <;> simp_all [word,List.replicate_succ,pow_succ']
lemma double {A : Type} [Ring A] [Algebra K A] (a : A) : a+a=0 := by rw [← two_smul K, show (2:K)=0 by decide, zero_smul]

def xor {α : Type} [DecidableEq α] (xs ys : List α) := xs.foldr (fun x s => if x ∈ s then s.erase x else x::s) ys
def join {α β : Type} [DecidableEq β] (f : α → List β) (p : List α) : List β := p.foldr (fun a => xor (f a)) []
lemma erase_lin {α A : Type} [DecidableEq α] [Ring A] [Algebra K A] (f : α → A) (a : α) (xs : List α) (h : a ∈ xs) : lin f (xs.erase a) = f a + lin f xs := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    by_cases e : b = a
    · subst b; simp [lin, ← add_assoc, double]
    · simp [e, lin, ih (by simpa [Ne.symm e] using h), add_left_comm]
lemma lin_xor {α A : Type} [DecidableEq α] [Ring A] [Algebra K A] (f : α → A) (xs ys : List α) : lin f (xor xs ys) = lin f xs + lin f ys := by
  induction xs with
  | nil => simp [xor,lin]
  | cons a t ih =>
    change lin f (if a ∈ xor t ys then (xor t ys).erase a else a::xor t ys) = _
    split <;> simp_all [lin, erase_lin, add_assoc]
lemma lin_join {α β A : Type} [DecidableEq β] [Ring A] [Algebra K A] (f : β → A) (g : α → List β) (xs : List α) : lin f (join g xs) = lin (fun a => lin f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => change lin f (xor _ (join g t)) = _; rw [lin_xor, ih]; rfl
lemma eq_xor {α A : Type} [DecidableEq α] [Ring A] [Algebra K A] (f : α → A) (u v : List α) (h : (xor u v).isEmpty = true) : lin f u = lin f v := by
  have e := congrArg (lin f) (List.isEmpty_iff.mp h)
  rw [lin_xor] at e
  exact add_right_cancel (e.trans (double (lin f v)).symm)

def rules : List Rule := [([1,0],[[0,1]]),([2,0],[[0,2]]),([2,1],[[1,2]]),([3,0],[[0,3],[2]]),([3,1],[[1,3],[0,2]]),([3,2],[[2,3]]),([4,0],[[0,4],[3]]),([4,1],[[1,4],[0,3]]),([4,2],[[2,4]]),([4,3],[[3,4],[2,3]]),([0,0,0,0],[]),([1,1,1,1],[]),([2,2],[]),([3,3,3,3],[]),(List.replicate 8 4,[])]
def OK {A : Type} [Ring A] (g : L → A) := ∀ r ∈ rules, word g r.1 = lin (word g) r.2

def pref : W → W → Option W
  | [],w => some w
  | a::u,b::v => if a.val == b.val then pref u v else none
  | _,_ => none
lemma pref_ok (u w v : W) (h : pref u w = some v) : u++v=w := by
  induction u generalizing w with
  | nil => simpa [pref,eq_comm] using h
  | cons a u ih => cases w with
    | nil => simp [pref] at h
    | cons b w => by_cases e : a=b <;> simp_all [pref,Fin.ext_iff] <;> exact ih w h

def headR (w : W) : List Rule → Option P
  | [] => none
  | (u,p)::t => match pref u w with
    | none => headR w t
    | some v => some (p.map (·++v))
def step : W → Option P
  | [] => none
  | g::s => (headR (g::s) rules).orElse fun _ => (step s).map fun p => p.map (g::·)
def nf : Nat → W → P
  | 0,w => [w]
  | n+1,w => match step w with
    | none => [w]
    | some p => join (nf n) p
lemma head_ok {A : Type} [Ring A] (g : L → A) (w : W) (rs : List Rule) (ok : ∀ r ∈ rs, word g r.1 = lin (word g) r.2) {p} (h : headR w rs = some p) : word g w = lin (word g) p := by
  induction rs with
  | nil => simp [headR] at h
  | cons r t ih =>
    obtain ⟨u,v⟩ := r
    cases e : pref u w with
    | none => exact ih (fun r hr => ok r (by simp [hr])) (by simpa [headR,e] using h)
    | some b =>
      simp [headR,e] at h
      subst p
      rw [← pref_ok u w b e,lin_map,word_append]
      simp only [word_append]
      rw [show word g u = lin (word g) v from ok (u,v) (by simp)]
      exact map_lin (AddMonoidHom.mulRight _) _ _
lemma step_ok {A : Type} [Ring A] (g : L → A) (ok : OK g) (w : W) {p} (h : step w = some p) : word g w = lin (word g) p := by
  induction w generalizing p with
  | nil => simp [step] at h
  | cons a w ih =>
    cases e : headR (a::w) rules with
    | some q => simp [step,e] at h; subst p; exact head_ok g _ _ ok e
    | none =>
      cases e' : step w with
      | none => simp [step,e,e'] at h
      | some q => simp [step,e,e'] at h; subst p; rw [lin_map,word,ih e']; exact map_lin (AddMonoidHom.mulLeft (g a)) _ _
lemma nf_ok {A : Type} [Ring A] [Algebra K A] (g : L → A) (ok : OK g) (n : Nat) (w : W) : lin (word g) (nf n w) = word g w := by
  induction n generalizing w with
  | zero => simp [nf,lin]
  | succ n ih => cases e : step w with
    | none => simp [nf,e,lin]
    | some p => simp [nf,e,lin_join,ih,step_ok g ok w e]

def rel (a b : FreeAlgebra K L) := ∃ r ∈ rules, a = word (FreeAlgebra.ι K) r.1 ∧ b = lin (word (FreeAlgebra.ι K)) r.2
abbrev H := RingQuot rel
abbrev gen (l : L) : H := RingQuot.mkAlgHom K rel (FreeAlgebra.ι K l)
lemma gen_ok : OK gen := by
  intro r hr
  simpa only [map_word,map_lin] using RingQuot.mkAlgHom_rel K (show rel _ _ from ⟨r,hr,rfl,rfl⟩)
def lift {B : Type} [Ring B] [Algebra K B] (g : L → B) (hg : OK g) : H →ₐ[K] B := RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K g, by
  rintro _ _ ⟨r,hr,rfl,rfl⟩
  simpa only [map_word,map_lin,FreeAlgebra.lift_ι_apply] using hg r hr⟩
@[simp] lemma lift_gen {B : Type} [Ring B] [Algebra K B] (g : L → B) (hg : OK g) (l : L) : lift g hg (gen l) = g l := by simp [lift, gen]
lemma hom_ext {B : Type} [Ring B] [Algebra K B] (f g : H →ₐ[K] B) (h : ∀ l, f (gen l) = g (gen l)) : f = g := RingQuot.ringQuot_ext' K _ _ (FreeAlgebra.hom_ext (funext h))
lemma gen_top : Algebra.adjoin K (Set.range gen) = ⊤ := by
  apply top_unique
  intro t ht
  clear ht
  obtain ⟨a,rfl⟩ := RingQuot.mkAlgHom_surjective K rel t
  induction a using FreeAlgebra.induction with
  | grade0 => simp
  | grade1 x => exact Algebra.subset_adjoin ⟨x,rfl⟩
  | add x y hx hy => simpa using (Algebra.adjoin K (Set.range gen)).add_mem hx hy
  | mul x y hx hy => simpa using (Algebra.adjoin K (Set.range gen)).mul_mem hx hy

open TensorProduct

def runW {ι : Type} [DecidableEq ι] (a : L → ι → List ι) (w : W) (i : ι) := w.foldr (fun g => join (a g)) [i]
def delta : L → List (W × W)
  | 0 => [([0],[]),([],[0])]
  | 1 => [([1],[]),([],[1]),([0],[0])]
  | 2 => [([2],[]),([],[2])]
  | 3 => [([3],[]),([],[3]),([0],[2])]
  | _ => [([4],[]),([],[4]),([0],[3]),([1],[2])]
def dact (g : L) (i : W × W) := join (fun (a,b) => (nf 80 (a++i.1)).product (nf 80 (b++i.2))) (delta g)
section
variable {A : Type} [Ring A] [Algebra K A] (g : L → A)
def atom (i : W × W) : A ⊗[K] A := word g i.1 ⊗ₜ[K] word g i.2
def ds (l : L) := lin (atom g) (delta l)
lemma prod_ev (u v : P) : lin (atom g) (u.product v) = lin (word g) u ⊗ₜ[K] lin (word g) v := by
  induction u with
  | nil => simp [List.product,lin]
  | cons a s ih =>
    change lin _ (v.map _ ++ s.product v) = _
    rw [lin_append,lin_map,ih,lin, TensorProduct.add_tmul]
    congr 1
    exact (map_lin ((TensorProduct.mk K A A) (word g a)) _ _).symm
lemma dact_ev (ok : OK g) (l : L) (i : W × W) : lin (atom g) (dact l i) = ds g l * atom g i := by
  rw [dact,lin_join (atom g)]
  simp only [prod_ev,nf_ok g ok,word_append,ds]
  simpa only [atom, AddMonoidHom.mulRight_apply, Algebra.TensorProduct.tmul_mul_tmul] using (map_lin (AddMonoidHom.mulRight (atom g i)) (atom g) (delta l)).symm
lemma run_delta (ok : OK g) (w : W) (i : W × W) : lin (atom g) (runW dact w i) = word (ds g) w * atom g i := by
  induction w with
  | nil => simp [runW,lin,word]
  | cons l w ih =>
    change lin (atom g) (join (dact l) (runW dact w i)) = _
    rw [lin_join (atom g)]; simp_rw [dact_ev g ok]
    calc
      _ = ds g l * lin (atom g) (runW dact w i) := (map_lin (AddMonoidHom.mulLeft _) _ _).symm
      _ = _ := by rw [ih,word,mul_assoc]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma ds_ok (ok : OK g) : OK (ds g) := by
  have c : rules.all (fun r => (xor (runW dact r.1 ([],[])) (join (fun w => runW dact w ([],[])) r.2)).isEmpty) = true := by decide
  intro r hr
  have h := eq_xor (atom g) _ _ (List.all_eq_true.mp c r hr)
  simpa only [lin_join,run_delta g ok,atom,word,← Algebra.TensorProduct.one_def,mul_one] using h
abbrev biOf {e : A →ₐ[K] K} {d : A →ₐ[K] A ⊗[K] A} (ed : ∀ i, e (g i) = 0) (dd : ∀ i, d (g i) = ds g i) (h : ∀ (B : Type) [Ring B] [Algebra K B] (f₁ f₂ : A →ₐ[K] B), (∀ l, f₁ (g l) = f₂ (g l)) → f₁ = f₂) : Bialgebra K A := by
  refine Bialgebra.ofAlgHom d e ?_ ?_ ?_
  all_goals
    apply h
    intro l
    fin_cases l <;> simp [ds,delta,atom,lin,word,dd,ed,TensorProduct.add_tmul,TensorProduct.tmul_add,Algebra.TensorProduct.one_def] <;> abel
end
abbrev eps := lift (fun _ => (0:K)) (by unfold OK; decide)
abbrev com := lift (ds gen) (ds_ok gen gen_ok)
abbrev bi := biOf gen (e := eps) (d := com) (lift_gen _ _) (lift_gen _ _) (fun _ _ _ => hom_ext)

def lo (n : Nat) : W := List.replicate (n%4) 0 ++ List.replicate (n/4%4) 1 ++ List.replicate (n/16%2) 2 ++ List.replicate (n/32%4) 3
def codeL (w : W) := w.count 0 + 4*w.count 1 + 16*w.count 2 + 32*w.count 3
def wt (w : W) := w.count 0 + 2*w.count 1 + 3*w.count 2 + 2*w.count 3 + w.count 4
abbrev IJ := Fin 128 × Fin 8
def deg (ij : IJ) := wt (lo ij.1) + ij.2
def vec (ij : IJ) : H := word gen (lo ij.1) * (gen 4)^ij.2.val
def Filt (n : Nat) : Submodule K H := Submodule.span K {a | ∃ ij, n ≤ deg ij ∧ a = vec ij}
lemma decF (n : Nat) : Filt (n+1) ≤ Filt n := Submodule.span_mono (by rintro x ⟨i,h,rfl⟩; exact ⟨i,by omega,rfl⟩)
lemma fmax : Filt 26 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨ij,h,rfl⟩
  have hh : ∀ i : Fin 128, wt (lo i) ≤ 18 := by decide
  have := hh ij.1
  have := ij.2.isLt
  unfold deg at h
  omega
lemma lin_mem {ι A : Type} [Ring A] [Algebra K A] (f : ι → A) (s : List ι) (V : Submodule K A) (h : ∀ i ∈ s, f i ∈ V) : lin f s ∈ V := by
  induction s with
  | nil => exact V.zero_mem
  | cons a t ih => exact V.add_mem (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
lemma z8 : gen 4 ^ 8 = 0 := by
  simpa only [word_rep,lin] using gen_ok (List.replicate 8 4,[]) (by decide)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
lemma closed_lower : (List.finRange 128).all (fun i => (List.finRange 5).all (fun l => (nf 80 (l::lo i)).all fun t => decide (codeL t < 128 ∧ t = lo (codeL t) ++ List.replicate (t.count 4) 4 ∧ wt (lo i) < wt (lo (codeL t)) + t.count 4))) = true := by decide
lemma leftFil (l : L) (n : ℕ) (b : H) (hb : b ∈ Filt n) : gen l * b ∈ Filt (n+1) := by
  induction hb using Submodule.span_induction with
  | mem x h =>
    rcases h with ⟨⟨i,j⟩,hi,rfl⟩
    change gen l * (word gen (lo i) * gen 4^j.val) ∈ _
    rw [← mul_assoc, ← show word gen (l::lo i) = gen l * word gen (lo i) from rfl, ← nf_ok gen gen_ok 80]
    change AddMonoidHom.mulRight (gen 4^j.val) _ ∈ _
    rw [map_lin]; apply lin_mem
    intro t ht
    have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp closed_lower i (by simp)) l (by simp)) t ht
    obtain ⟨hi',ht',hwt⟩ := of_decide_eq_true hp
    change word gen t * gen 4 ^ j.val ∈ _
    rw [show word gen t = word gen (lo (codeL t)) * gen 4^(t.count 4) by simpa only [word_append,word_rep] using congrArg (word gen) ht',mul_assoc,← pow_add]
    by_cases hj : t.count 4 + j.val < 8
    · apply Submodule.subset_span
      exact ⟨(⟨codeL t,hi'⟩, ⟨_,hj⟩), by dsimp [deg] at hi ⊢; omega, rfl⟩
    · rw [pow_eq_zero_of_le (by omega : 8 ≤ t.count 4 + j.val) z8, mul_zero]
      exact (Filt _).zero_mem
  | zero => simp
  | add a b ha hb ia ib => simpa [mul_add] using (Filt _).add_mem ia ib
  | smul t a ha ia => simpa [mul_smul_comm] using (Filt _).smul_mem t ia
lemma lowering (a : H) : ∀ n b, b ∈ Filt n → (algebraMap K H (eps a) - a) * b ∈ Filt (n+1) := by
  have ha : a ∈ Algebra.adjoin K (Set.range gen) := gen_top ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    intro n b hb
    have e : algebraMap K H (eps (gen l)) - gen l = gen l := by
      rw [show eps (gen l) = 0 from lift_gen _ _ _, map_zero,zero_sub]
      exact neg_eq_iff_add_eq_zero.mpr (double (gen l))
    rw [e]
    exact leftFil l n b hb
  | algebraMap c => simp
  | add a b _ _ ia ib =>
    intro n v hv
    convert (Filt _).add_mem (ia _ _ hv) (ib _ _ hv) using 1 <;> simp only [map_add,add_mul,sub_mul] <;> abel
  | mul a b _ _ ia ib =>
    intro n v hv
    have hv' := ib n v hv
    have hvb : b*v ∈ Filt n := by
      have hs := (Filt n).smul_mem (eps b) hv
      rw [Algebra.smul_def] at hs
      simpa [sub_mul] using (Filt n).sub_mem hs (decF n hv')
    have h := (Filt (n+1)).add_mem ((Filt _).smul_mem (eps a) hv') (ia n (b*v) hvb)
    convert h using 1 <;> simp only [Algebra.smul_def,map_mul,sub_mul,mul_sub,mul_assoc] <;> abel
lemma fullF : Filt 0 = ⊤ := by
  have h1 : (1:H) ∈ Filt 0 := Submodule.subset_span ⟨(0,0), Nat.zero_le _, by simp [vec,lo,word]⟩
  apply top_unique
  intro a _
  simpa [Algebra.smul_def] using (Filt 0).sub_mem ((Filt 0).smul_mem (eps a) h1) (decF 0 (lowering a 0 1 h1))
lemma fd : FiniteDimensional K H := by
  constructor
  rw [← fullF]
  apply Submodule.fg_def.mpr
  refine ⟨_, ?_, rfl⟩
  exact (Set.finite_range vec).subset (by rintro a ⟨ij,_,rfl⟩; exact ⟨ij,rfl⟩)

open Coalgebra WithConv LinearMap
lemma hopf_of_fil {k A : Type} [Field k] [Ring A] [Bialgebra k A] (F : ℕ → Submodule k A) (h0 : F 0 = ⊤) {d : ℕ} (hd : F d = ⊥) (hf : ∀ n (a b : A), b ∈ F n → (algebraMap k A (Coalgebra.counit a) - a) * b ∈ F (n+1)) : Nonempty (HopfAlgebra k A) := by
  let t : WithConv (A →ₗ[k] A) := 1 - toConv LinearMap.id
  have mem (n : ℕ) (a : A) : ((t^n).ofConv a) ∈ F n := by
    induction n generalizing a with
    | zero => rw [h0]; trivial
    | succ n ih => let r := Coalgebra.Repr.arbitrary k a; rw [pow_succ',r.convMul_apply]; exact (F _).sum_mem fun i _ => hf n (r.left i) _ (ih (r.right i))
  have hn : IsNilpotent t := by
    refine ⟨d, WithConv.ext ?_⟩
    ext a
    simpa [hd] using mem d a
  have hu : IsUnit (toConv (LinearMap.id (R := k) (M := A))) := by simpa [t] using hn.isUnit_one_sub
  obtain ⟨u,hu⟩ := hu
  exact ⟨HopfAlgebra.ofConvInverse (↑u⁻¹ : WithConv (A →ₗ[k] A)).ofConv (by rw [← hu]; exact u.inv_mul) (by rw [← hu]; exact u.mul_inv)⟩
lemma hops : Nonempty (HopfAlgebra K H) := by
  letI := bi
  exact hopf_of_fil Filt fullF fmax (fun n a => lowering a n)
lemma localH : IsLocalRing H := by
  have nil (a : H) : IsNilpotent (algebraMap K H (eps a) - a) := by
    have h (n : ℕ) : (algebraMap K H (eps a) - a)^n ∈ Filt n := by
      induction n with
      | zero => rw [fullF]; trivial
      | succ n ih => rw [pow_succ']; exact lowering _ _ _ ih
    exact ⟨26, by simpa [fmax] using h 26⟩
  have unit (a : H) (ha : eps a ≠ 0) : IsUnit a := by
    have h := (nil ((eps a)⁻¹ • a)).isUnit_one_sub
    have h' : IsUnit ((eps a)⁻¹ • a) := by simpa [ha] using h
    simpa [Algebra.smul_def, ← mul_assoc, ← map_mul, ha] using ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K H)).mul h'
  have : Nontrivial H := ⟨0,1,fun h => zero_ne_one (α := K) (by simpa using congrArg eps h)⟩
  constructor
  intro a b hab
  by_cases h : eps a = 0
  · right; apply unit; have hh := congrArg eps hab; simpa [h] using (show eps (a+b) ≠ 0 from hh ▸ by simp)
  · exact Or.inl (unit a h)

abbrev I := Fin 1024
abbrev V := I → K
def put (a b c d e : Nat) : List I := if a<4 ∧ b<4 ∧ c<2 ∧ d<4 ∧ e<8 then [Fin.ofNat _ (a+4*b+16*c+32*d+128*e)] else []
def oddt (n : Nat) (x : List I) := if n%2=1 then x else []
def act (g : L) (i : I) : List I :=
  let n := i.val
  let a := n%4
  let b := n/4%4
  let c := n/16%2
  let d := n/32%4
  let e := n/128
  match g.val with
  | 0 => put (a+1) b c d e
  | 1 => put a (b+1) c d e
  | 2 => put a b (c+1) d e
  | 3 => put a b c (d+1) e ++ oddt a (put (a-1) b (c+1) d e) ++ oddt b (put (a+1) (b-1) (c+1) d e)
  | _ => put a b c d (e+1) ++ oddt a (put (a-1) b c (d+1) e) ++ oddt b (put (a+1) (b-1) c (d+1) e) ++ oddt (a/2) (put (a-2) b (c+1) d e) ++ oddt (a*b) (put a (b-1) (c+1) d e) ++ oddt (b/2) (put (a+2) (b-2) (c+1) d e) ++ oddt d (put a b (c+1) d e)
def opG (g : L) : (Module.End K V)ᵐᵒᵖ := MulOpposite.op {
  toFun := fun f i => lin f (act g i)
  map_add' := by intro f h; funext i; change lin (f+h) (act g i) = lin f (act g i) + lin h (act g i); induction act g i <;> simp_all [lin,add_add_add_comm]
  map_smul' := by intro c f; funext i; change lin (c • f) (act g i) = c * lin f (act g i); induction act g i <;> simp_all [lin,mul_add] }
def evalOp (f : V) (i : I) : (Module.End K V)ᵐᵒᵖ →+ K where
  toFun h := h.unop f i
  map_zero' := rfl
  map_add' _ _ := rfl
lemma run_eval (w : W) (f : V) (i : I) : evalOp f i (word opG w) = lin f (runW act w i) := by
  induction w generalizing f with
  | nil => simp [evalOp,word,runW,lin]
  | cons g w ih =>
    change evalOp ((opG g).unop f) i (word opG w) = lin f (join _ _)
    rw [ih,lin_join]; rfl
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma op_ok : OK opG := by
  have c : (List.finRange 1024).all (fun i => rules.all (fun r => (xor (runW act r.1 i) (join (fun w => runW act w i) r.2)).isEmpty)) = true := by decide
  intro r hr
  apply MulOpposite.unop_injective
  apply LinearMap.ext; intro f; funext i
  change evalOp f i (word opG r.1) = evalOp f i (lin (word opG) r.2)
  rw [map_lin,run_eval]; simp only [run_eval, ← lin_join]
  exact eq_xor f _ _ (List.all_eq_true.mp (List.all_eq_true.mp c i (by simp)) r hr)
def T := vec (127,7)
lemma top_ne : T ≠ 0 := by
  intro h
  change word gen (lo 127) * gen 4 ^ 7 = 0 at h
  rw [← word_rep, ← word_append] at h
  have hh := congrArg (lift opG op_ok) h
  simp only [map_word,lift_gen,map_zero] at hh
  have he := congrArg (evalOp (fun _ => 1) 0) hh
  rw [run_eval, show runW act (lo 127 ++ List.replicate 7 4) 0 = [1023] by decide] at he
  simpa [lin] using he

def coeffs : P := [111,109,107,103,101,99].map lo
def q := lin (word gen) coeffs
lemma comm_q : gen 4*q = word gen (lo 127) + q*gen 4 := by
  have hc : (xor (join (fun w => nf 80 (4::w)) coeffs) (lo 127 :: coeffs.map (·++[4]))).isEmpty = true := by decide
  have h := eq_xor (word gen) _ _ hc
  rw [lin_join,lin,lin_map] at h
  simp only [nf_ok gen gen_ok,word_append,word,mul_one] at h
  exact (map_lin (AddMonoidHom.mulLeft (gen 4)) (word gen) coeffs).trans (h.trans (congrArg (word gen (lo 127) + ·) (map_lin (AddMonoidHom.mulRight (gen 4)) (word gen) coeffs).symm))
lemma notsym : ¬ OMA.S_mo_202339.IsSymmetricAlgebra K H := by
  rintro ⟨f,hl,hr⟩
  have hT : T ∈ Filt 25 := Submodule.subset_span ⟨(127,7),by decide,rfl⟩
  have atT (a : H) : a*T = eps a • T := by
    have h := lowering a 25 T hT
    rwa [fmax,Submodule.mem_bot,sub_mul,sub_eq_zero,← Algebra.smul_def,eq_comm] at h
  have tr (a b : H) : f 1 (a*b) = f 1 (b*a) := by
    have h₁ := hr 1 a b
    have h₂ := hl a 1 b
    simpa using h₁.symm.trans (by simpa using h₂)
  have hz : f 1 T = 0 := by
    have h := tr (gen 4) (q*gen 4^7)
    rw [← mul_assoc,comm_q,add_mul,mul_assoc,← pow_succ',z8,mul_zero,add_zero,mul_assoc,← pow_succ,z8,mul_zero,map_zero] at h
    exact h
  apply top_ne
  apply f.injective
  ext a
  have h := hl T 1 a
  simpa [atT,hz] using h
end HX

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202339.main) := by
  intro h
  exact HX.notsym (@h HX.K HX.H _ _ _ HX.hops.some HX.fd HX.localH)