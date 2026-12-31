import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-!
# A lower bound on the number of occupied cells in an additive chart

Let the seven X and Y coordinates project to m different diagonal sums.
Suppose the 15-bit equations are rigid after pinning two values of X.
The span of their evaluation vectors has dimension at least 11 + m.
The proof counts small integer charts with two equal X coordinates
and both minima zero. Their combined widths are at most 15625.

If six matchings omit six distinct projected levels with opposite-sided
spare factors, their five differences impose another five independent
equations on the evaluation vectors. Thus at least 16 + m cells occur.
-/

namespace DigitCount
open Finset Function
open scoped Classical

def box (n k : ℕ) : Finset (Fin n → ℕ) :=
  (univ : Finset (Fin n → Fin (k+1))).image fun f i => (f i).val

def internal (n k : ℕ) : Finset (Fin n → ℕ) :=
  (univ : Finset (Fin n → Fin k)).image fun f i => (f i).val + 1

def anchored (n k : ℕ) := box n k \ internal n k

lemma mem_box {n k : ℕ} {f : Fin n → ℕ} : f ∈ box n k ↔ ∀ i, f i ≤ k := by
  constructor
  · intro h
    obtain ⟨g,_,rfl⟩ := mem_image.mp h
    exact fun i => Nat.le_of_lt_succ (g i).isLt
  · intro h
    exact mem_image.mpr ⟨fun i => ⟨f i,Nat.lt_succ_of_le (h i)⟩,mem_univ _,rfl⟩

lemma mem_internal {n k : ℕ} {f : Fin n → ℕ} :
    f ∈ internal n k ↔ (∀ i, f i ≤ k) ∧ (∀ i, 0 < f i) := by
  constructor
  · intro h
    obtain ⟨g,_,rfl⟩ := mem_image.mp h
    exact ⟨fun i => (g i).isLt, fun _ => Nat.succ_pos _⟩
  · rintro ⟨h,h'⟩
    refine mem_image.mpr ⟨fun i => ⟨f i-1,by have := h i;have := h' i;omega⟩,mem_univ _,?_⟩
    funext i
    exact Nat.sub_add_cancel (h' i)

lemma mem_anchored {n k : ℕ} {f : Fin n → ℕ} :
    f ∈ anchored n k ↔ (∀ i, f i ≤ k) ∧ ∃ i, f i = 0 := by
  simp only [anchored,mem_sdiff,mem_box,mem_internal]
  constructor
  · rintro ⟨h,g⟩
    have le : ¬ ∀ i, 0 < f i := fun bad => g ⟨h,bad⟩
    push Not at le
    obtain ⟨i,hi⟩ := le
    exact ⟨h,i,Nat.eq_zero_of_le_zero hi⟩
  · rintro ⟨h,i,hi⟩
    exact ⟨h,fun bad => (bad.2 i).ne' hi⟩

lemma subset {n k l : ℕ} (h : k ≤ l) : anchored n k ⊆ anchored n l := by
  intro f hf
  obtain ⟨le,e⟩ := mem_anchored.mp hf
  exact mem_anchored.mpr ⟨fun i => (le i).trans h,e⟩

lemma card (n k : ℕ) : (anchored n k).card = (k+1)^n-k^n := by
  have sub : internal n k ⊆ box n k := fun _ h => mem_box.mpr (mem_internal.mp h).1
  have i : Injective (fun f : Fin n → Fin (k+1) => fun j => (f j).val) :=
    fun _ _ e => funext fun j => Fin.ext (congrFun e j)
  have j : Injective (fun f : Fin n → Fin k => fun j => (f j).val+1) :=
    fun _ _ e => funext fun z => Fin.ext (Nat.succ.inj (congrFun e z))
  rw [anchored,card_sdiff_of_subset sub,internal,box,card_image_of_injective _ i,
    card_image_of_injective _ j]
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin]

abbrev Data := (Fin 6 → ℕ) × (Fin 7 → ℕ)

def low (t : Fin 20) := 781*t.val
def high (t : Fin 20) := 781*(t.val+1)

def Suitable (M : Finset Data) := ∀ d ∈ M,
    (∀ i j, d.1 i + d.2 j ≤ 15625) ∧ (∃ i, d.1 i=0) ∧ (∃ j, d.2 j=0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma build (pool : (n : ℕ) → ℕ → Finset (Fin n → ℕ))
    (inc : ∀ {n k l}, k≤l → pool n k ⊆ pool n l)
    (ok : ∀ {n k} {f : Fin n → ℕ}, f∈pool n k → (∀ i, f i ≤ k) ∧ ∃ i, f i=0)
    (size : ∀ n k, (pool n k).card=(k+1)^n-k^n) :
    ∃ M : Finset Data, Suitable M ∧ 31251^10 < M.card := by
  let band := fun t : Fin 20 =>
    (pool 6 (high t) \ pool 6 (low t)) ×ˢ pool 7 (15625-high t)
  have blocks (t u : Fin 20) (le : t<u) : Disjoint (band t) (band u) := by
    apply disjoint_left.mpr
    intro z ht hu
    unfold band at ht hu
    have a := (mem_sdiff.mp (mem_product.mp ht).1).1
    have b := (mem_sdiff.mp (mem_product.mp hu).1).2
    exact b (inc (by unfold low high;omega) a)
  refine ⟨univ.biUnion band,?_,?_⟩
  · intro d h
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp h
    unfold band at ht
    obtain ⟨a,b⟩ := mem_product.mp ht
    obtain ⟨le₁,e₁⟩ := ok (mem_sdiff.mp a).1
    obtain ⟨le₂,e₂⟩ := ok b
    refine ⟨fun i j => ?_,e₁,e₂⟩
    have := le₁ i
    have := le₂ j
    have lt : high t ≤ 15625 := by unfold high;omega
    omega
  have count (t) :
      (band t).card =
        (((high t+1)^6-(high t)^6)-((low t+1)^6-(low t)^6))*
        ((15625-high t+1)^7-(15625-high t)^7) := by
    unfold band
    rw [card_product,card_sdiff_of_subset (inc (by unfold low high;omega)),size,size,size]
  have dis : (↑(univ : Finset (Fin 20)) : Set (Fin 20)).PairwiseDisjoint band := by
    intro t _ u _ ne
    exact (ne.lt_or_gt.elim (blocks t u) (fun h => (blocks u t h).symm))
  rw [card_biUnion dis]
  simp only [count]
  decide +kernel

lemma exist : ∃ M : Finset Data, Suitable M ∧ 31251^10 < M.card :=
  build anchored subset (fun h => mem_anchored.mp h) card

end DigitCount

namespace ChartDimension
open Finset Module Function
open scoped Classical

abbrev R := Fin 7
abbrev H := Fin 6
abbrev Word := Fin 31251

/-- Coordinates separating the elements of a finite-dimensional subspace. -/
theorem detecting {E : Type} [Fintype E] (d : ℕ)
    (V : Submodule ℚ (E → ℚ)) (dim : finrank ℚ V ≤ d) :
    ∃ B : Finset E, B.card ≤ d ∧ ∀ a ∈ V, (∀ e ∈ B, (a : E → ℚ) e=0) → a=0 := by
  induction d generalizing V with
  | zero =>
    have zero : finrank ℚ V=0 := by omega
    have eq := (Submodule.finrank_eq_zero.mp zero)
    refine ⟨∅,by simp,fun x hx _ => ?_⟩
    rwa [eq,Submodule.mem_bot] at hx
  | succ n ih =>
    by_cases z : ∀ a ∈ V, (a : E → ℚ)=0
    · exact ⟨∅,by simp,fun a ha _ => z a ha⟩
    push Not at z
    obtain ⟨a,ha,ne⟩ := z
    obtain ⟨e,he⟩ := Function.ne_iff.mp ne
    let U := V ⊓ LinearMap.ker (LinearMap.proj e)
    have mem (x : E → ℚ) : x ∈ U ↔ x ∈ V ∧ x e=0 := by
      simp only [U,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.proj_apply]
    have cut : U < V := lt_of_le_not_ge inf_le_left (fun sub => he ((mem a).mp (sub ha)).2)
    have lt := Submodule.finrank_lt_finrank_of_lt cut
    obtain ⟨B,hB,ok⟩ := ih U (by omega)
    refine ⟨insert e B,le_trans (card_insert_le _ _) (by omega),?_⟩
    intro x hx f
    exact ok x ((mem _).mpr ⟨hx,f _ (mem_insert_self _ _)⟩)
      (fun y hy => f y (mem_insert_of_mem hy))

def rigid (X Y : R → ℚ) (a b : R) : Prop :=
  ∀ U V : R → Word,
    (∀ i j k, X i+Y j=X k+Y k → ((U i).val : ℚ)+(V j).val=(U k).val+(V k).val) →
    U a=U b → ∀ i, U i=U a ∧ V i=V a

def signature (X Y : R → ℚ) := univ.image fun i => X i+Y i

def cells (X Y : R → ℚ) :=
  (univ : Finset (R × R)).filter fun a => X a.1 + Y a.2 ∈ signature X Y

variable {X Y : R → ℚ}

def slot (z : cells X Y) : signature X Y :=
  ⟨X z.val.1+Y z.val.2,(mem_filter.mp z.property).2⟩

def cell (i j k : R) (e : X i+Y j=X k+Y k) : cells X Y :=
  ⟨(i,j),mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨k,mem_univ _,e.symm⟩⟩⟩

open DigitCount


lemma collapse (a b : R) : ∃ ρ : R → H, Surjective ρ ∧ ρ a=ρ b := by
  have c : Fintype.card {i : R // i ≠ a} = Fintype.card H := by
    simp [R,H,Fintype.card_subtype_compl]
  let e := Fintype.equivOfCardEq c
  let j := if h : b ≠ a then e ⟨b,h⟩ else 0
  let ρ := fun i => if h : i ≠ a then e ⟨i,h⟩ else j
  refine ⟨ρ,?_,?_⟩
  · intro i
    let t := e.symm i
    exact ⟨t.val,by simp only [ρ,dif_pos t.property,Subtype.coe_eta,t,e.apply_symm_apply]⟩
  · by_cases h : b=a
    · rw [h]
    · simp [ρ,h,j]

lemma pick (z : signature X Y) : ∃ e : cells X Y, slot e=z := by
  obtain ⟨i,_,hi⟩ := mem_image.mp z.property
  exact ⟨cell i i i rfl,Subtype.ext hi⟩

lemma same_digit {α : Type} (f g : α → ℕ)
    (a : ∃ i, f i=0) (b : ∃ i, g i=0)
    (c : ∀ i j, (f i:ℚ)-g i=(f j:ℚ)-g j) : f=g := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  funext k
  have first := c k i
  have second := c k j
  rw [hi,Nat.cast_zero] at first
  rw [hj,Nat.cast_zero] at second
  exact_mod_cast (show (f k:ℚ)=g k by linarith [Nat.cast_nonneg (α:=ℚ) (g i), Nat.cast_nonneg (α:=ℚ) (f j)])

def value (ρ : R → H) (d : Data) (e : cells X Y) : ℕ :=
  d.1 (ρ e.val.1)+d.2 e.val.2

def reading (ρ : R → H) (d : Data) (f : signature X Y → ℚ) (e : cells X Y) : ℚ :=
  (value ρ d e : ℚ)-f (slot e)

lemma short {sample : Finset Data} (sample_ok : Suitable sample) (ρ : R → H) (d : sample) (e : cells X Y) : value ρ d.val e ≤ 15625 :=
  (sample_ok _ d.property).1 _ _

lemma faithful {sample : Finset Data} (sample_ok : Suitable sample) (a b : R) (rig : rigid X Y a b)
    (ρ : R → H) (sur : Surjective ρ) (pin : ρ a=ρ b)
    (d e : sample) (f g : signature X Y → ℚ) (eq : reading ρ d.val f=reading ρ e.val g) :
    d=e := by
  obtain ⟨ld,xd,yd⟩ := sample_ok _ d.property
  obtain ⟨le,xe,ye⟩ := sample_ok _ e.property
  let U : R → Word := fun i => ⟨d.val.1 (ρ i)+(15625-e.val.1 (ρ i)),by
    have := ld (ρ i) 0
    omega⟩
  let V : R → Word := fun i => ⟨d.val.2 i+(15625-e.val.2 i),by
    have := ld 0 i
    omega⟩
  have pu (i) : ((U i).val:ℚ)=(d.val.1 (ρ i):ℚ)-e.val.1 (ρ i)+15625 := by
    have h : e.val.1 (ρ i) ≤ 15625 := by have := le (ρ i) 0;omega
    simp only [U,Nat.cast_add,Nat.cast_sub h]
    norm_num
    ring
  have pv (i) : ((V i).val:ℚ)=(d.val.2 i:ℚ)-e.val.2 i+15625 := by
    have h : e.val.2 i ≤ 15625 := by have := le 0 i;omega
    simp only [V,Nat.cast_add,Nat.cast_sub h]
    norm_num
    ring
  have diff (z : cells X Y) : ((U z.val.1).val:ℚ)+(V z.val.2).val=
      f (slot z)-g (slot z)+31250 := by
    have h := congrFun eq z
    simp only [reading,value,Nat.cast_add] at h
    rw [pu,pv]
    linarith only [h]
  have h := rig U V (by
    intro i j k p
    have same : slot (cell i j k p)=slot (cell k k k (X:=X) (Y:=Y) rfl) := Subtype.ext p
    have l := diff (cell i j k p)
    rw [same] at l
    exact l.trans (diff (cell k k k rfl)).symm)
    (Fin.ext (by dsimp only [U];rw [pin]))
  apply Subtype.ext
  refine Prod.ext (same_digit _ _ xd xe ?_) (same_digit _ _ yd ye ?_)
  · intro i j
    obtain ⟨i,rfl⟩ := sur i
    obtain ⟨j,rfl⟩ := sur j
    have z := pu i
    rw [(h i).1,← (h j).1,pu] at z
    exact (add_right_cancel z).symm
  · intro i j
    have z := pv i
    rw [(h i).2,← (h j).2,pv] at z
    exact (add_right_cancel z).symm

theorem sample_bound (a b : R) (rig : rigid X Y a b)
    (V : Submodule ℚ (cells X Y → ℚ))
    (incl : ∀ ρ d (f : signature X Y → ℚ), reading ρ d f ∈ V)
    (pull : ∀ f : signature X Y → ℚ, (fun e => f (slot e)) ∈ V) :
    11 + (signature X Y).card ≤ finrank ℚ V := by
  obtain ⟨sample,sample_ok,enough⟩ := DigitCount.exist
  obtain ⟨ρ,sur,pin⟩ := collapse a b
  choose rep ok using fun z : signature X Y => pick z
  let π : V →ₗ[ℚ] (signature X Y → ℚ) :=
    { toFun := fun x z => x.val (rep z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have onto : Surjective π := by
    intro f
    refine ⟨⟨_,pull f⟩,?_⟩
    funext z
    exact congrArg f (ok z)
  let κ := V.subtype.comp (LinearMap.ker π).subtype
  have rank := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi,Fintype.card_coe] at rank
  by_contra! bad
  have small : finrank ℚ (LinearMap.range κ) ≤ 10 :=
    le_trans (LinearMap.finrank_range_le κ) (by omega)
  obtain ⟨B,hB,test⟩ := detecting 10 _ small
  let code := fun (d : sample) (z : B) =>
    (⟨value ρ d.val z.val+(15625-value ρ d.val (rep (slot z.val))),by
      have := short sample_ok ρ d z.val
      omega⟩:Word)
  let adjust := fun (d : sample) z => (value ρ d.val (rep z) : ℚ)
  let F := fun d : sample => reading ρ d.val (adjust d)
  have mem (d : sample) : F d ∈ LinearMap.range κ := by
    have h : (⟨F d,incl _ _ _⟩ : V) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker]
      funext z
      change (value ρ d.val (rep z):ℚ) - adjust d (slot (rep z)) = 0
      rw [ok]
      exact sub_self _
    exact ⟨⟨_,h⟩,rfl⟩
  have inj : Injective code := by
    intro d e same
    apply faithful sample_ok a b rig ρ sur pin d e (adjust d) (adjust e)
    apply sub_eq_zero.mp
    apply test _ ((LinearMap.range κ).sub_mem (mem d) (mem e))
    intro z hz
    have eq := congrArg (fun w : Word => (w.val:ℚ)) (congrFun same ⟨z,hz⟩)
    simp only [code,Nat.cast_add,Nat.cast_sub (short sample_ok ρ d (rep (slot z))),
      Nat.cast_sub (short sample_ok ρ e (rep (slot z)))] at eq
    apply sub_eq_zero.mpr
    dsimp only [reading,F,adjust]
    linarith only [eq]
  have count := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at count
  exact enough.not_ge (le_trans count (Nat.pow_le_pow_right (by decide) hB))


/-- Every non-empty subfamily has a root outside its own target set. -/
lemma pivot (A B T : H → ℚ)
    (distinct : ∀ i, A i ≠ B i)
    (apart : ∀ i j, i≠j → Disjoint ({A i,B i} : Finset ℚ) {A j,B j})
    (J : Finset H) (ne : J.Nonempty) :
    ∃ h ∈ J, ∃ x ∈ ({A h,B h} : Finset ℚ), x ∉ J.image T := by
  let R := fun i => ({A i,B i} : Finset ℚ)
  have dis : (↑J : Set H).PairwiseDisjoint R := fun i _ j _ ij => apart i j ij
  have n : (J.biUnion R).card=J.card*2 := by
    rw [card_biUnion dis]
    simp only [R,card_pair (distinct _),sum_const,smul_eq_mul]
  by_contra! fail
  have sub : J.biUnion R ⊆ J.image T := by
    intro x hx
    obtain ⟨h,hh,hx⟩ := mem_biUnion.mp hx
    exact fail h hh x hx
  have le := (card_le_card sub).trans card_image_le
  have pos := card_pos.mpr ne
  omega

lemma interpolate (A B T : H → ℚ)
    (distinct : ∀ i, A i ≠ B i)
    (apart : ∀ i j, i≠j → Disjoint ({A i,B i} : Finset ℚ) {A j,B j})
    (g : H → ℚ) (J : Finset H) :
    ∃ f : ℚ → ℚ, ∀ h ∈ J, f (A h)+f (B h)-f (T h)=g h := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with e|ne
    · exact ⟨fun _ => 0,by simp [e]⟩
    obtain ⟨h,hh,x,xh,out⟩ := pivot A B T distinct apart J ne
    obtain ⟨f,hf⟩ := ih (J.erase h) (erase_ssubset hh)
    let delta := g h-(f (A h)+f (B h)-f (T h))
    let F := fun y => f y + if y=x then delta else 0
    refine ⟨F,?_⟩
    intro k hk
    have nt : T k ≠ x := fun eq => out (eq ▸ mem_image_of_mem T hk)
    by_cases eq : k=h
    · subst k
      rcases mem_insert.mp xh with e|e
      · rw [e] at nt
        unfold F
        simp only [e,ite_true,if_neg (distinct h).symm,if_neg nt,add_zero]
        unfold delta
        ring
      · have e' := mem_singleton.mp e
        rw [e'] at nt
        unfold F
        simp only [e',ite_true,if_neg (distinct h),if_neg nt,add_zero]
        unfold delta
        ring
    · have no : x ∉ ({A k,B k} : Finset ℚ) := fun u =>
        disjoint_left.mp (apart k h eq) u xh
      have na : A k ≠ x := fun e => no (e ▸ mem_insert_self _ _)
      have nb : B k ≠ x := fun e => no (e ▸ mem_insert_of_mem (mem_singleton_self _))
      simp only [F,if_neg na,if_neg nb,if_neg nt,add_zero]
      exact hf k (mem_erase.mpr ⟨eq,hk⟩)

lemma spareMap (A B T : H → ℚ) (L D : ℚ) (neg : D < 0)
    (inj : Injective T) (roots : ∀ h, A h + B h = T h + L ∧ (A h-L)*(B h-L)=D)
    (g : H → ℚ) : ∃ f : ℚ → ℚ, ∀ h, f (A h)+f (B h)-f (T h)=g h := by
  have diff (h) : A h ≠ B h := by
    intro e
    have p := (roots h).2
    rw [e] at p
    exact neg.not_ge (p ▸ mul_self_nonneg _)
  have recov (h) (x : ℚ) (hx : x ∈ ({A h,B h} : Finset ℚ)) :
      (x-L)*(T h-x)=D := by
    obtain ⟨s,d⟩ := roots h
    rcases mem_insert.mp hx with e|e
    · rw [e,show T h-A h=B h-L by linarith,d]
    · rw [mem_singleton.mp e,show T h-B h=A h-L by linarith,mul_comm,d]
  have dis (h k) (ne : h≠k) : Disjoint ({A h,B h} : Finset ℚ) {A k,B k} := by
    apply disjoint_left.mpr
    intro x xh xk
    have d := recov h x xh
    have nz := left_ne_zero_of_mul (d.trans_ne neg.ne)
    exact ne (inj (sub_left_injective (mul_left_cancel₀ nz (d.trans (recov k x xk).symm))))
  obtain ⟨f,hf⟩ := interpolate A B T diff dis g univ
  exact ⟨f,fun h => hf h (mem_univ _)⟩

/-- In the absence of matchings, rigid additive labels already force this many cells. -/
lemma weak (a b : R) (rig : rigid X Y a b) :
    11+(signature X Y).card ≤ (cells X Y).card := by
  have h := sample_bound a b rig ⊤ (by simp) (by simp)
  simpa using h

lemma strong (a b : R) (rig : rigid X Y a b)
    (P Q : H → Equiv.Perm R)
    (add : ∀ h i, X i+Y (P h i)=X (Q h i)+Y (Q h i))
    (w : R → R → ℚ) (A B T : H → ℚ) (L D : ℚ) (neg : D < 0)
    (inj : Injective T) (roots : ∀ h, A h + B h = T h + L ∧ (A h-L)*(B h-L)=D)
    (mass : ∀ h (f : ℚ → ℚ),
      (∑ i, f (w i (P h i)))+f (T h)=f (A h)+f (B h)+(∑ k, f (T k))) :
    16+(signature X Y).card ≤ (cells X Y).card := by
  let M := fun h i => cell i (P h i) (Q h i) (add h i)
  let Z := fun i => slot (cell i i i (X:=X) (Y:=Y) rfl)
  have zs (h i) : slot (M h i)=Z (Q h i) := Subtype.ext (add h i)
  let diag := fun (ρ : R → H) (d : Data) (f : signature X Y → ℚ) =>
    (∑ i, (d.1 (ρ i):ℚ))+(∑ i, (d.2 i:ℚ))- ∑ i, f (Z i)
  have eq (h : H) (ρ : R → H) (d : Data) (f : signature X Y → ℚ) :
      (∑ i, reading ρ d f (M h i))=diag ρ d f := by
    have v (i) : reading ρ d f (M h i)=(d.1 (ρ i):ℚ)+d.2 (P h i)-
        f (Z (Q h i)) := by
      unfold reading value
      rw [Nat.cast_add,zs]
      rfl
    simp only [v,sum_sub_distrib,sum_add_distrib]
    rw [Equiv.sum_comp (P h) (fun i => (d.2 i:ℚ)),Equiv.sum_comp (Q h) (fun i => f (Z i))]
  let π : (cells X Y → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
    { toFun := fun f h => (∑ i, f (M h.succ i)) - (∑ i, f (M 0 i))
      map_add' := by
        intro f g
        funext h
        simp only [Pi.add_apply,sum_add_distrib]
        ring
      map_smul' := by
        intro c f
        funext h
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum,mul_sub] }
  have sur : Surjective π := by
    intro g
    obtain ⟨f,hf⟩ := spareMap A B T L D neg inj roots (Fin.cons 0 g)
    refine ⟨fun e => f (w e.val.1 e.val.2),?_⟩
    funext h
    change (∑ i, f (w i (P h.succ i)))-(∑ i, f (w i (P 0 i)))=g h
    have u := hf h.succ
    have v := hf 0
    simp only [Fin.cons_succ] at u
    simp only [Fin.cons_zero] at v
    linarith only [u,v,mass h.succ f,mass 0 f]
  have dim := sample_bound a b rig (LinearMap.ker π) (by
    intro ρ d f
    rw [LinearMap.mem_ker]
    funext h
    exact sub_eq_zero.mpr ((eq h.succ ρ d f).trans (eq 0 ρ d f).symm)) (by
    intro f
    rw [LinearMap.mem_ker]
    funext h
    change (∑ i, f (slot (M h.succ i)))-(∑ i, f (slot (M 0 i)))=0
    simp only [zs]
    rw [Equiv.sum_comp (Q h.succ) (fun i => f (Z i)),Equiv.sum_comp (Q 0) (fun i => f (Z i)),
      sub_self])
  have ident := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_coe] at ident
  omega


/-- The strong estimate in the notation of the opposite-sided chart. -/
theorem from_diagonal (a b : R) (rig : rigid X Y a b)
    (P Q : H → Equiv.Perm R)
    (add : ∀ h i, X i+Y (P h i)=X (Q h i)+Y (Q h i))
    (s r : ℚ) (T : H → ℚ) (L G : ℚ)
    (inj : Injective T) (pos : 0<G) :
    let w := fun i j => s*X i+r*Y j
    (∀ h k, (∃ i, w i (P h i)=T k) ↔ k≠h) →
    (∑ i, w i i)=(∑ k, T k)+L →
    (∑ i, (w i i)^2)=(∑ k, (T k)^2)+L^2+2*G →
    16+(signature X Y).card ≤ (cells X Y).card := by
  intro w hit one two
  have pack (h) : ∃ u v : ℚ, (u+v=T h+L ∧ (u-L)*(v-L)= -G) ∧
      ∀ f : ℚ → ℚ, (∑ i, f (w i (P h i)))+f (T h)=f u+f v+∑ k, f (T k) := by
    let z := fun i => w i (P h i)
    obtain ⟨p,q,_,_,f⟩ := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.leftovers
      (univ.image T) (by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]) (T h)
      (mem_image_of_mem _ (mem_univ _)) z (by
        intro x hx ne
        obtain ⟨k,_,rfl⟩ := mem_image.mp hx
        exact (hit h k).mpr (fun i => ne (congrArg T i)))
    have mass (F : ℚ → ℚ) : (∑ i, F (z i))+F (T h)=F (z p)+F (z q)+∑ k, F (T k) := by
      rw [f F,sum_image inj.injOn]
    obtain ⟨t₁,t₂⟩ := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.moments X Y s r P Q add h
    have o : (∑ i, z i)=(∑ k, T k)+L := t₁.trans one
    have u : (∑ i, (z i)^2)=(∑ k, (T k)^2)+L^2+2*G := t₂.trans two
    have m := mass id
    simp only [id_eq] at m
    have sum : z p+z q=T h+L := by linarith only [o,m]
    have sq : (z p)^2+(z q)^2=(T h)^2+L^2-2*(-G) := by
      linarith only [u,mass (fun x => x^2)]
    exact ⟨z p,z q,⟨sum,by linear_combination ((z p+z q+T h-L)/2)*sum - sq/2⟩,mass⟩
  choose A B h using pack
  exact strong a b rig P Q add w A B T L (-G) (neg_neg_of_pos pos) inj
    (fun k => (h k).1) (fun k => (h k).2)

lemma unfold_cells (X Y : R → ℚ) :
    cells X Y = ((univ : Finset (R × R)).filter fun a => ∃ z, X a.1+Y a.2=X z+Y z) := by
  ext e
  simp only [cells,signature,mem_filter,mem_image,mem_univ,true_and]
  exact exists_congr fun z => eq_comm

end ChartDimension

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro X Y a b reg P Q add s r T L G inj pos w hit one two
  have h := ChartDimension.from_diagonal a b (X:=X) (Y:=Y) reg P Q add s r T L G inj pos hit one two
  rw [ChartDimension.unfold_cells] at h
  exact h
