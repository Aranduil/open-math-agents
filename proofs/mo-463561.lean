import OMAStatements.S_mo_463561
import Mathlib

/-!
# Counting at all scales removes the extra logarithm

Use a maximal separated set at each scale, ending with radius s. Join
ordered pairs within R mesh radii, including the loops. Coarse points
have boundedly many children by the local packing estimate. Register
children by local numbers and the name of their parent. Two neighboring
children have neighboring parents, so each coarse edge needs only a
fixed number of bits for the next level. The budgets form a geometric
sum. This is where we avoid the logarithmic cost of giving a global
address to every edge.

At the finest level transfer names and chains between nets. Break a
geodesic into pieces of length (R−2)s, except for a possibly shorter
last piece. Each piece costs at most Rs in the other space. Reverse
the operation to get the other inequality, losing at most s at each
end. Finally choose the least depth spanning the diameter bound.
-/

namespace Pinched
open OMA.S_mo_463561 Finset Real
noncomputable section

abbrev Graph := Finset (ℕ × ℕ)
def cap (n R k : ℕ) := 5^n * (4*R+1)^n * (2^n)^k
def bits (n R : ℕ) := 5^n * (4*R+1)^n * (9^n*9^n)
def children (n : ℕ) (G : Graph) : Graph :=
  (G ×ˢ (range (9^n) ×ˢ range (9^n))).image fun t =>
    (Nat.pair t.1.1 t.2.1,Nat.pair t.1.2 t.2.2)

/-- A small edge can only join children of neighboring parents. -/
def library (n R : ℕ) : ℕ → Finset Graph
| 0 => {{(0,0)}}
| k+1 => (library n R k).biUnion fun G =>
    ((children n G).powerset).filter fun H => H.card ≤ cap n R (k+1)

lemma cap_pos (n R k : ℕ) : 1 ≤ cap n R k := by
  unfold cap
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

lemma cap_mem (n R k : ℕ) (G : Graph) (u : G ∈ library n R k) : G.card ≤ cap n R k := by
  cases k with
  | zero =>
    rw [library,mem_singleton] at u
    rw [u,card_singleton]
    exact cap_pos _ _ _
  | succ k =>
    rw [library] at u
    obtain ⟨_,_,b⟩ := mem_biUnion.mp u
    exact (mem_filter.mp b).2

lemma library_card (n R : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (library n R k).card ≤ 2^(bits n R * (2^n)^k) := by
  induction k with
  | zero =>
    rw [library,card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ k ih =>
    let b := bits n R * (2^n)^k
    have h {G : Graph} (hg : G ∈ library n R k) : (children n G).card ≤ b := by
      refine card_image_le.trans ?_
      rw [card_product,card_product,card_range]
      refine (Nat.mul_le_mul_right _ (cap_mem n R k G hg)).trans_eq ?_
      unfold cap b bits
      ring
    rw [library]
    refine (card_biUnion_le_card_mul _ _ (2^b) ?_).trans ?_
    · intro G hg
      apply (card_filter_le _ _).trans
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (h hg)
    · refine (Nat.mul_le_mul_right _ ih).trans ?_
      rw [←pow_add,pow_succ (2^n),←mul_assoc]
      change 2^(b+b) ≤ 2^(b*2^n)
      rw [←mul_two]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left b (by simpa using Nat.pow_le_pow_right (show 0<2 by decide) hn))

end
end Pinched

namespace Pinched
open OMA.S_mo_463561 Finset Real
noncomputable section
variable {X : Type} [MetricSpace X] {n R k : ℕ} {δ r : ℝ}

def spaced (r : ℝ) (S : Finset X) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < dist x y
def mesh (r : ℝ) (S : Finset X) := ∀ x, ∃ y ∈ S, dist x y ≤ r

lemma local_card (h : comparison n δ X) (hr : 0 < r) {S : Finset X} (hS : spaced r S)
    (x : X) (m : ℕ) :
    (S.filter fun y => dist x y ≤ (m:ℝ)*r).card ≤ (4*m+1)^n := by
  apply h.2.2.2 r hr _ _ x m
  · exact fun _ hy => (mem_filter.mp hy).2
  · exact fun _ ha _ hb => hS _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1

lemma global_card (h : comparison n δ X) (hr : 0 < r)
    (big : π / √δ ≤ (2:ℝ)^k*r)
    {S : Finset X} (hS : spaced r S) : S.card ≤ 5^n * (2^n)^k := by
  let x := Classical.choice h.1
  have b (y : X) (_ : y ∈ S) : dist x y ≤ ((2^k:ℕ):ℝ)*r := by
    push_cast
    exact (h.2.1 x y).trans big
  refine (h.2.2.2 r hr S hS x (2^k) b).trans ?_
  have p : 1 ≤ 2^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [←pow_mul,Nat.mul_comm n k,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by omega) n

lemma net_exists (h : comparison n δ X) (hr : 0 < r)
    (big : π / √δ ≤ (2:ℝ)^k*r) : ∃ S : Finset X, spaced r S ∧ mesh r S := by
  classical
  let A : Set ℕ := {m | ∃ S : Finset X, spaced r S ∧ S.card = m}
  have b : BddAbove A := by
    refine ⟨5^n*(2^n)^k,?_⟩
    rintro _ ⟨S,u,rfl⟩
    exact global_card h hr big u
  have e : A.Nonempty := ⟨0,∅,by simp [spaced]⟩
  obtain ⟨S,u,c⟩ := Nat.sSup_mem e b
  refine ⟨S,u,?_⟩
  intro x
  by_contra! bad
  have a : x ∉ S := fun p => by simpa using (hr.trans (bad x p))
  have z : spaced r (insert x S) := by
    intro v av w aw t
    rcases mem_insert.mp av with rfl|hv <;> rcases mem_insert.mp aw with rfl|hw
    · exact (t rfl).elim
    · exact bad w hw
    · rw [dist_comm];exact bad v hv
    · exact u v hv w hw t
  have q := le_csSup b (show (insert x S).card ∈ A from ⟨_,z,rfl⟩)
  rw [card_insert_of_notMem a,c] at q
  omega

def edges (R : ℕ) (r : ℝ) (S : Finset X) (l : X → ℕ) : Graph :=
  S.biUnion fun x => (S.filter fun y => dist x y ≤ (R:ℝ)*r).image fun y => (l x,l y)

lemma enters {S : Finset X} {l : X → ℕ} {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (d : dist x y ≤ (R:ℝ)*r) :
    (l x,l y) ∈ edges R r S l :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,d⟩,rfl⟩⟩

lemma edgecount (h : comparison n δ X) (hr : 0 < r)
    (big : π / √δ ≤ (2:ℝ)^k*r) {S : Finset X} (hS : spaced r S) (l : X → ℕ) :
    (edges R r S l).card ≤ cap n R k := by
  refine (card_biUnion_le_card_mul _ _ ((4*R+1)^n)
    (fun x _ => card_image_le.trans (local_card h hr hS x R))).trans ?_
  refine (Nat.mul_le_mul_right _ (global_card h hr big hS)).trans_eq ?_
  unfold cap
  ring

end
end Pinched

namespace Pinched
open OMA.S_mo_463561 Finset Real
noncomputable section
variable {X : Type} [MetricSpace X] {n R k : ℕ} {δ r : ℝ}

lemma number (h : comparison n δ X) (hr : 0 < r)
    {S : Finset X} (sep : spaced r S) (p : X → X) (d : ∀ x, dist x (p x) ≤ 2*r) :
    ∃ j : X → ℕ, (∀ x ∈ S, j x < 9^n) ∧
      ∀ x ∈ S, ∀ y ∈ S, p x = p y → j x = j y → x = y := by
  classical
  let B (a : X) := S.filter fun y => dist a y ≤ (2:ℝ)*r
  let idx (a x : X) : ℕ := if u : x ∈ B a then ((B a).equivFin ⟨x,u⟩).val else 0
  have memB (x : X) (hx : x ∈ S) : x ∈ B (p x) := mem_filter.mpr ⟨hx,by rw [dist_comm];exact d x⟩
  refine ⟨fun x => idx (p x) x,?_,?_⟩
  · intro x hx
    have b : (B (p x)).card ≤ 9^n := by
      simpa [B] using local_card h hr sep (p x) 2
    dsimp only [idx]
    rw [dif_pos (memB x hx)]
    exact lt_of_lt_of_le (Fin.isLt _) b
  intro x hx y hy u v
  have a := memB x hx
  dsimp only at v
  rw [u] at a v
  unfold idx at v
  rw [dif_pos a,dif_pos (memB y hy)] at v
  exact congrArg Subtype.val ((B (p y)).equivFin.injective (Fin.ext v))

lemma levels (h : comparison n δ X) (hR : 4 ≤ R)
    (k : ℕ) (r : ℝ) (hr : 0 < r) (big : π / √δ ≤ (2:ℝ)^k*r) :
    ∃ (S : Finset X) (l : X → ℕ), mesh r S ∧ Set.InjOn l (S:Set X) ∧
      edges R r S l ∈ library n R k := by
  classical
  induction k generalizing r with
  | zero =>
    let x := Classical.choice h.1
    rw [pow_zero,one_mul] at big
    refine ⟨{x},fun _ => 0,fun y => ⟨x,mem_singleton_self _,(h.2.1 y x).trans big⟩,
      by rw [coe_singleton];exact Set.injOn_singleton _ _,?_⟩
    simp [edges,library,filter_singleton,show 0 ≤ (R:ℝ)*r by positivity]
  | succ k ih =>
    have pb : π / √δ ≤ (2:ℝ)^k*(2*r) := by rwa [←mul_assoc,←pow_succ]
    obtain ⟨T,l,m,l_inj,coarse⟩ := ih (2*r) (by positivity) pb
    choose p hp dp using m
    obtain ⟨S,sep,cov⟩ := net_exists h hr big
    obtain ⟨j,bj,inj⟩ := number h hr sep p dp
    let f := fun x => Nat.pair (l (p x)) (j x)
    refine ⟨S,f,cov,?_,?_⟩
    · intro x hx y hy eq
      obtain ⟨e1,e2⟩ := Nat.pair_eq_pair.mp eq
      exact inj x hx y hy (l_inj (hp x) (hp y) e1) e2
    rw [library]
    refine mem_biUnion.mpr ⟨_,coarse,mem_filter.mpr ⟨mem_powerset.mpr ?_,
      edgecount h hr big sep f⟩⟩
    intro z hz
    obtain ⟨x,hx,c⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp c
    obtain ⟨ys,xy⟩ := mem_filter.mp hy
    have q : dist (p x) (p y) ≤ (R:ℝ)*(2*r) := by
      have v := dp x
      rw [dist_comm] at v
      have a : (4:ℝ) ≤ R := by exact_mod_cast hR
      nlinarith [dp y,dist_triangle (p x) x y,dist_triangle (p x) y (p y)]
    exact mem_image.mpr ⟨((l (p x),l (p y)),j x,j y),
      mem_product.mpr ⟨enters (hp x) (hp y) q,mem_product.mpr
        ⟨mem_range.mpr (bj x hx),mem_range.mpr (bj y ys)⟩⟩,rfl⟩

end
end Pinched

namespace Pinched
open OMA.S_mo_463561 Finset Real
noncomputable section
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {n R : ℕ} {δ r : ℝ}
  {S : Finset X} {T : Finset Y} {l : X → ℕ} {m : Y → ℕ}

def lift (r : ℝ) (S : Finset X) (l : X → ℕ) (T : Finset Y) (m : Y → ℕ) (x : X) (y : Y) :=
  y ∈ T ∧ ∃ u ∈ S, dist x u ≤ r ∧ l u = m y

lemma choose_center (eq : edges R r S l = edges R r T m) (hr : 0 < r)
    (h : mesh r S) (x : X) : ∃ y, lift r S l T m x y := by
  obtain ⟨u,a,b⟩ := h x
  have e : (l u,l u) ∈ edges R r T m := by
    rw [←eq]
    exact enters a a (by rw [dist_self];positivity)
  obtain ⟨y,c,d⟩ := mem_biUnion.mp e
  obtain ⟨_,_,v⟩ := mem_image.mp d
  exact ⟨y,c,u,a,b,(congrArg Prod.fst v).symm⟩

lemma short (eq : edges R r S l = edges R r T m) (inj : Set.InjOn m (T:Set Y))
    {x z : X} {y w : Y} (xy : lift r S l T m x y) (zw : lift r S l T m z w)
    (d : dist x z ≤ ((R:ℝ)-2)*r) : dist y w ≤ (R:ℝ)*r := by
  obtain ⟨ay,u,au,du,eu⟩ := xy
  obtain ⟨aw,v,av,dv,ev⟩ := zw
  have b : dist u v ≤ (R:ℝ)*r := by
    rw [dist_comm] at du
    linarith [dist_triangle u x z,dist_triangle u z v]
  have e := enters (l:=l) au av b
  rw [eq,eu,ev] at e
  obtain ⟨a,ha,k⟩ := mem_biUnion.mp e
  obtain ⟨c,hc,s⟩ := mem_image.mp k
  obtain ⟨cc,t⟩ := mem_filter.mp hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj s |>.imp (fun u => inj ha ay u) (fun v => inj cc aw v)
  exact t

def factor (R : ℕ) := 1 + 2 / ((R:ℝ)-2)

lemma reach (g : comparison n δ X) (eq : edges R r S l = edges R r T m)
    (hR : 4 ≤ R) (hr : 0 < r) (h : mesh r S) (inj : Set.InjOn m (T:Set Y))
    (x z : X) (y w : Y) (xy : lift r S l T m x y) (zw : lift r S l T m z w) :
    dist y w ≤ factor R * dist x z + (R:ℝ)*r := by
  have a : (4:ℝ) ≤ R := by exact_mod_cast hR
  have rp : 0 < (R:ℝ)-2 := by linarith
  let D := ((R:ℝ)-2)*r
  have dp : 0 < D := by unfold D;positivity
  have prod : factor R * D = (R:ℝ)*r := by
    unfold factor D
    field_simp
    ring
  have small {x : X} {y : Y} (c : lift r S l T m x y) (d : dist x z ≤ D) :
      dist y w ≤ factor R * dist x z + (R:ℝ)*r :=
    (short eq inj c zw d).trans (le_add_of_nonneg_left
      (mul_nonneg (by unfold factor;positivity) dist_nonneg))
  obtain ⟨k,hk⟩ := exists_nat_gt (dist x z / D)
  replace hk := (div_lt_iff₀ dp).mp hk
  induction k generalizing x y with
  | zero => exact small xy (by push_cast at hk;linarith)
  | succ k ih =>
    by_cases d : dist x z ≤ D
    · exact small xy d
    obtain ⟨u,du,dz⟩ := g.2.2.1 x z D dp (lt_of_not_ge d)
    obtain ⟨v,c⟩ := choose_center eq hr h u
    have a1 := short eq inj xy c du.le
    have a2 := ih u v c (by push_cast at hk;linarith)
    rw [dz] at a2
    linarith [dist_triangle y v w]

end
end Pinched

namespace Pinched
open OMA.S_mo_463561 Finset Real
noncomputable section
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {n R k : ℕ} {δ r : ℝ}
  {S : Finset X} {T : Finset Y} {l : X → ℕ} {m : Y → ℕ}

lemma reverse {x : X} {y : Y} (hr : 0 < r) (xy : lift r S l T m x y) :
    ∃ u, lift r T m S l y u ∧ dist x u ≤ r := by
  obtain ⟨b,u,c,d,e⟩ := xy
  exact ⟨u,⟨c,y,b,(dist_self y).trans_le hr.le,e.symm⟩,d⟩

lemma match_near (gx : comparison n δ X) (gy : comparison n δ Y)
    (hR : 4 ≤ R) (hr : 0 < r)
    (hS : mesh r S) (hT : mesh r T)
    (hL : Set.InjOn l (S:Set X)) (hM : Set.InjOn m (T:Set Y))
    (eq : edges R r S l = edges R r T m) : near R r X Y := by
  choose f hf using choose_center eq hr hS
  refine ⟨f,?_,?_,?_⟩
  · intro y
    obtain ⟨x,xy⟩ := choose_center eq.symm hr hT y
    obtain ⟨u,xu,d⟩ := reverse hr xy
    have rp : (4:ℝ) ≤ R := by exact_mod_cast hR
    have a := short eq hM (hf x) xu (by
      rw [dist_self];exact mul_nonneg (by linarith) hr.le)
    rw [dist_comm] at d
    exact ⟨x,by linarith [dist_triangle (f x) u y]⟩
  · intro x z
    have a := reach gx eq hR hr hS hM x z _ _ (hf x) (hf z)
    unfold factor at a
    linarith
  intro x z
  obtain ⟨u,a,b⟩ := reverse hr (hf x)
  obtain ⟨w,c,d⟩ := reverse hr (hf z)
  rw [dist_comm] at d
  have q := reach gy eq.symm hR hr hT hL _ _ _ _ a c
  unfold factor at q
  linarith [dist_triangle x u w,dist_triangle x w z]

lemma count (hn : 1 ≤ n) (hR : 4 ≤ R) (hr : 0 < r)
    (big : π / √δ ≤ (2:ℝ)^k*r)
    (I : Type) (X : I → Type) [∀ i, MetricSpace (X i)]
    (h : ∀ i, comparison n δ (X i))
    (sep : ∀ i j, near R r (X i) (X j) → near R r (X j) (X i) → i = j) :
    Finite I ∧ Nat.card I ≤ 2^(bits n R * (2^n)^k) := by
  classical
  choose S l cov inj codes using fun i => levels (h i) hR k r hr big
  let f : I → ↥(library n R k) := fun i => ⟨edges R r (S i) (l i),codes i⟩
  have one : Function.Injective f := by
    intro i j e
    have a : edges R r (S i) (l i) = edges R r (S j) (l j) := congrArg Subtype.val e
    exact sep i j
      (match_near (h i) (h j) hR hr (cov i) (cov j) (inj i) (inj j) a)
      (match_near (h j) (h i) hR hr (cov j) (cov i) (inj j) (inj i) a.symm)
  refine ⟨Finite.of_injective f one,(Nat.card_le_card_of_injective f one).trans ?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact library_card n R hn k

end
end Pinched

namespace Pinched
open OMA.S_mo_463561 Real
noncomputable section

lemma depth (s δ : ℝ) (hs : 0 < s) (hu : s ≤ 1) (hd : 0 < δ) (hw : δ ≤ 1) :
    ∃ k : ℕ, π / √δ ≤ (2:ℝ)^k*s ∧ (2:ℝ)^k ≤ (2*π/s)*(1 / √δ) := by
  have hp : 0 < √δ := by positivity
  have q : √δ ≤ 1 := by simpa using sqrt_le_sqrt hw
  have e : ∃ k : ℕ, π / √δ ≤ (2:ℝ)^k*s := by
    obtain ⟨k,u⟩ := pow_unbounded_of_one_lt (π / √δ / s) (by norm_num : (1:ℝ)<2)
    exact ⟨k,((div_lt_iff₀ hs).mp u).le⟩
  let k := Nat.find e
  refine ⟨k,Nat.find_spec e,?_⟩
  have b : ∀ i < k, (2:ℝ)^i*s < π / √δ :=
    fun i hi => lt_of_not_ge (Nat.find_min e hi)
  cases he : k with
  | zero =>
    rw [pow_zero]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu hp.le,pi_gt_three]
  | succ j =>
    have v := (lt_div_iff₀ hp).mp (b j (by omega))
    rw [pow_succ]
    field_simp
    linarith

end
end Pinched
open OMA.S_mo_463561 Real Pinched

theorem OMA.solution : type_of% @OMA.S_mo_463561.main := by
  intro n R hn hR s hs hu
  have bits_pos : 0 < bits n R := by unfold bits;positivity
  have lp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(log 2 * bits n R) * (2*π/s)^n,by positivity,?_⟩
  intro δ hd hw I X _ h sep
  obtain ⟨k,big,b⟩ := Pinched.depth s δ hs hu hd hw
  obtain ⟨u,v⟩ := Pinched.count hn hR hs big I X h sep
  refine ⟨u,?_⟩
  let L := bits n R * (2^n)^k
  calc
    (Nat.card I : ℝ) ≤ (2:ℝ)^L := by exact_mod_cast v
    _ = exp ((L:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b n)
        (show 0 ≤ log 2 * bits n R by positivity)
      unfold L
      push_cast
      rw [←pow_mul,Nat.mul_comm n k,pow_mul]
      rw [mul_pow] at z
      linarith
