import OMAReductions.R_mo_296204_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open Classical Polynomial Set
namespace Grid296204

abbrev B := ℝ × ℝ
abbrev P := ℝ[X] × ℝ[X]

def Same (x y : ℝ) := (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0)

variable {x y z w : ℝ}

lemma Same.pos (h : Same x y) : 0 < x ↔ 0 < y := by
  unfold Same at h
  grind

lemma Same.rev (h : Same x y) : Same y x := ⟨h.1.symm,h.2.symm⟩

lemma Same.cancel (h : Same x y) (hn : x ≠ 0) (hm : Same (x*z) (y*w)) :
    Same z w := by
  have hy := mt h.2.mpr hn
  have hh := hm.1
  rw [mul_neg_iff,mul_neg_iff,h.1,h.pos] at hh
  have he := hm.2
  simp only [mul_eq_zero,hn,hy,false_or] at he
  have ht := h.pos
  unfold Same at *
  grind

def gen (A : Set B) : ℕ → Set B
  | 0 => A ∪ {0,1}
  | n+1 => gen A n ∪ image2 (· + ·) (gen A n) (gen A n) ∪
    image2 (· - ·) (gen A n) (gen A n) ∪ image2 (· * ·) (gen A n) (gen A n)

variable {A T : Set B} {i j k m n d D : ℕ} {a b : B}

lemma grow (A : Set B) : Monotone (gen A) := by
  apply monotone_nat_of_le_succ
  intro n a ha
  rw [gen]
  exact Or.inl (Or.inl (Or.inl ha))

lemma gz (A : Set B) (n : ℕ) : (0 : B) ∈ gen A n :=
  grow A (Nat.zero_le n) (by simp [gen])

lemma go (A : Set B) (n : ℕ) : (1 : B) ∈ gen A n :=
  grow A (Nat.zero_le n) (by simp [gen])

lemma ga (ha : a ∈ gen A n) (hb : b ∈ gen A n) : a+b ∈ gen A (n+1) := by
  rw [gen]
  exact Or.inl (Or.inl (Or.inr ⟨a,ha,b,hb,rfl⟩))

lemma gs (ha : a ∈ gen A n) (hb : b ∈ gen A n) : a-b ∈ gen A (n+1) := by
  rw [gen]
  exact Or.inl (Or.inr ⟨a,ha,b,hb,rfl⟩)

lemma gm (ha : a ∈ gen A n) (hb : b ∈ gen A n) : a*b ∈ gen A (n+1) := by
  rw [gen]
  exact Or.inr ⟨a,ha,b,hb,rfl⟩

lemma gen_ind {R : ℕ → B → Prop}
    (base : ∀ a ∈ gen A 0, R 0 a)
    (up : ∀ n a, R n a → R (n+1) a)
    (add : ∀ n a b, R n a → R n b → R (n+1) (a+b))
    (sub : ∀ n a b, R n a → R n b → R (n+1) (a-b))
    (mul : ∀ n a b, R n a → R n b → R (n+1) (a*b)) :
    ∀ n a, a ∈ gen A n → R n a := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    intro c hc
    rw [gen] at hc
    rcases hc with ((h|⟨a,ha,b,hb,rfl⟩)|⟨a,ha,b,hb,rfl⟩)|⟨a,ha,b,hb,rfl⟩
    · exact up n c (ih c h)
    · exact add n a b (ih a ha) (ih b hb)
    · exact sub n a b (ih a ha) (ih b hb)
    · exact mul n a b (ih a ha) (ih b hb)

lemma gf (h : A.Finite) (n : ℕ) : (gen A n).Finite := by
  induction n with
  | zero => rw [gen]; exact h.union (by simp)
  | succ n ih =>
    rw [gen]
    exact ((ih.union (ih.image2 _ ih)).union (ih.image2 _ ih)).union (ih.image2 _ ih)

def Good (A : Set B) (n : ℕ) := ∀ a ∈ gen A n, Same a.1 a.2

lemma Good.down (h : Good A n) (e : m ≤ n) : Good A m :=
  fun a ha => h a (grow A e ha)

lemma natG (A : Set B) (n : ℕ) : ((n:ℝ),(n:ℝ)) ∈ gen A n := by
  induction n with
  | zero => rw [gen]; simp
  | succ n ih => simp only [Nat.cast_succ]; exact ga ih (go A n)

def cf (p : P) (i : ℕ) : B := (p.1.coeff i,p.2.coeff i)
def val (p : P) (x y : ℝ) : B := (p.1.eval x,p.2.eval y)
def Co (A : Set B) (n : ℕ) (p : P) := ∀ i, cf p i ∈ gen A n
def Match (p : P) (x y : ℝ) := Same (p.1.eval x) (p.2.eval y)
variable {p q : P}

lemma Co.up (h : Co A n p) (e : n ≤ m) : Co A m p := fun i => grow A e (h i)

lemma degreeR (h : Co A n p) (g : Good A n) : p.2.natDegree = p.1.natDegree := by
  have e (i : ℕ) : p.1.coeff i = 0 ↔ p.2.coeff i = 0 := (g _ (h i)).2
  apply le_antisymm
  · by_contra! hh
    have hz := (e _).mp (coeff_eq_zero_of_natDegree_lt hh)
    have hp := leadingCoeff_eq_zero.mp (show p.2.leadingCoeff = 0 from hz)
    simp [hp] at hh
  · by_contra! hh
    have hz := (e _).mpr (coeff_eq_zero_of_natDegree_lt hh)
    have hp := leadingCoeff_eq_zero.mp (show p.1.leadingCoeff = 0 from hz)
    simp [hp] at hh

def tailP (p : P) : P := (p.1.divX,p.2.divX)

lemma tailCo (h : Co A n p) : Co A n (tailP p) := by
  intro i
  simp only [tailP,cf,coeff_divX]
  exact h (i+1)

lemma horner (p : ℝ[X]) (x : ℝ) :
    p.eval x = p.divX.eval x * x + p.coeff 0 := by
  simpa only [eval_add,eval_mul,eval_X,eval_C] using
    (congrArg (eval x) (divX_mul_X_add p)).symm

lemma evalG (h : Co A n p) (hl : p.1.natDegree ≤ d) (hr : p.2.natDegree ≤ d)
    (t : (x,y) ∈ gen A n) : val p x y ∈ gen A (n+2*d) := by
  induction d generalizing p with
  | zero =>
    have e : val p x y = cf p 0 := by
      unfold val cf
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hl),
        eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hr)]
      simp
    rw [e,mul_zero,add_zero]
    exact h 0
  | succ d ih =>
    have ht := ih (tailCo h)
      (by simp only [tailP,natDegree_divX_eq_natDegree_tsub_one]; omega)
      (by simp only [tailP,natDegree_divX_eq_natDegree_tsub_one]; omega)
    have he : val p x y = val (tailP p) x y * (x,y) + cf p 0 :=
      Prod.ext (horner _ _) (horner _ _)
    rw [he, show n+2*(d+1) = n+2*d+1+1 by omega]
    exact ga (gm ht (grow A (by omega : n ≤ n+2*d) t)) (grow A (by omega) (h 0))

-- Reserve more coefficient operations for each drop of degree.
def cap (D d : ℕ) := D + 1 + (D-d)*(4*(D+1))
def cost (D : ℕ) := cap D 0 + 2*D
def Valid (A : Set B) (D : ℕ) (p : P) :=
  p.1.natDegree ≤ D ∧ Co A (cap D p.1.natDegree) p

lemma cap_le (D d : ℕ) : cap D d ≤ cost D := by
  have h : cap D d ≤ cap D 0 :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.zero_le d) D)) _
  exact h.trans (Nat.le_add_right _ _)

lemma gap (e : i < j) (h : j ≤ D) : cap D j + 4*(D+1) ≤ cap D i := by
  unfold cap
  rw [add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

lemma Valid.deg (h : Valid A D p) (g : Good A (cost D)) :
    p.2.natDegree = p.1.natDegree := degreeR h.2 (g.down (cap_le _ _))

lemma Valid.ends (h : Valid A D p) (g : Good A (cost D)) (t : x = -1 ∨ x = 1) :
    Match p x x := by
  have e : (x,x) ∈ gen A (cap D 0) := by
    rcases t with rfl|rfl
    · have ht : ((-1:ℝ),(-1:ℝ)) = (0:B)-1 := by ext <;> simp
      rw [ht]
      exact grow A (by unfold cap; omega : 0+1 ≤ cap D 0) (gs (gz A 0) (go A 0))
    · exact go _ _
  have hc : Co A (cap D 0) p := h.2.up (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.zero_le _) D)) _)
  exact g _ (evalG hc h.1 ((h.deg g).le.trans h.1) e)

def der (p : P) : P := (p.1.derivative,p.2.derivative)

lemma Valid.diff (h : Valid A D p) (hp : 0 < p.1.natDegree)
    (g : Good A (cost D)) : Valid A D (der p) := by
  have lt : (der p).1.natDegree < p.1.natDegree := natDegree_derivative_lt hp.ne'
  refine ⟨lt.le.trans h.1,fun i => ?_⟩
  simp only [cf,der,coeff_derivative]
  by_cases hi : i+1 ≤ D
  · have hn := grow A (show i+1 ≤ cap D p.1.natDegree by unfold cap; omega) (natG A (i+1))
    simp only [Nat.cast_succ] at hn
    have eg := gap lt h.1
    exact grow A (by omega : cap D p.1.natDegree + 1 ≤ cap D (der p).1.natDegree)
      (gm (h.2 (i+1)) hn)
  · have h1 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 (lt_of_not_ge hi))
    have h2 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((h.deg g).le.trans h.1) (lt_of_not_ge hi))
    simp only [h1,h2,zero_mul]
    exact gz _ _

def cut (q p : P) : P := (q.1.cancelLeads p.1,q.2.cancelLeads p.2)

lemma cutCo (hq : Co A n q) (hp : Co A n p)
    (eq : q.2.natDegree = q.1.natDegree) (ep : p.2.natDegree = p.1.natDegree)
    (le : q.1.natDegree ≤ p.1.natDegree) : Co A (n+2) (cut q p) := by
  intro i
  simp only [cf,cut,cancelLeads,eq,ep,tsub_eq_zero_of_le le,pow_zero,mul_one,
    coeff_sub,mul_assoc,coeff_C_mul,coeff_X_pow_mul',leadingCoeff]

  split_ifs
  · exact gs (gm (hq q.1.natDegree) (hp i))
      (gm (hp p.1.natDegree) (hq _))
  · exact gs (gm (hq q.1.natDegree) (hp i))
      (gm (hp p.1.natDegree) (gz A n))

lemma atRoot (g : Good A (cost D)) (hq : Valid A D q) (hn : 0 < q.1.natDegree)
    (ex : q.1.eval x = 0) (ey : q.2.eval y = 0)
    (test : ∀ r : P, Valid A D r → r.1.natDegree < q.1.natDegree → Match r x y)
    (m : ℕ) (hp : Co A n p) (hnp : p.1.natDegree ≤ m)
    (budget : n + 2*m ≤ cap D q.1.natDegree + 2*D)
    (start : cap D q.1.natDegree ≤ n) : Match p x y := by
  induction m generalizing n p with
  | zero =>
    have e : p.1.natDegree < q.1.natDegree := by omega
    exact test p ⟨e.le.trans hq.1,hp.up (by have := gap e hq.1; omega)⟩ e
  | succ m ih =>
    by_cases e : p.1.natDegree < q.1.natDegree
    · exact test p ⟨e.le.trans hq.1,hp.up (by have := gap e hq.1; omega)⟩ e
    have le := le_of_not_gt e
    have lt : (cut q p).1.natDegree < p.1.natDegree :=
      natDegree_cancelLeads_lt_of_natDegree_le_natDegree le (hn.trans_le le)
    have nc : n ≤ cost D := by
      unfold cost
      have hh : cap D q.1.natDegree ≤ cap D 0 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      omega
    have ep := degreeR hp (g.down nc)
    have eq := hq.deg g
    have hm := ih (cutCo (hq.2.up start) hp eq ep le) (by omega) (by omega) (by omega)
    have hl : Same q.1.leadingCoeff q.2.leadingCoeff := by
      unfold leadingCoeff
      rw [eq]
      exact g _ (grow A (cap_le _ _) (hq.2 _))
    have nz : q.1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
      intro h
      simp [h] at hn)
    apply hl.cancel nz
    simpa only [Match,cut,cancelLeads,eq,ep,tsub_eq_zero_of_le le,pow_zero,mul_one,
      eval_sub,eval_mul,eval_C,ex,ey,mul_zero,sub_zero] using hm

lemma finitePool (h : A.Finite) (g : Good A (cost D)) :
    {p : P | Valid A D p}.Finite := by
  let f (p : P) (i : Fin (D+1)) := cf p i
  have hs : {u : Fin (D+1) → B | ∀ i, u i ∈ gen A (cost D)}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin (D+1) => gen A (cost D)) (fun _ => gf h _)
  refine Set.Finite.of_injOn (f := f) ?_ ?_ hs
  · intro p hp i
    exact grow A (cap_le _ _) ((show Valid A D p from hp).2 i)
  · intro p hp q hq he
    change Valid A D p at hp
    change Valid A D q at hq
    have ec (i : ℕ) : cf p i = cf q i := by
      by_cases hi : i < D+1
      · exact congrFun he ⟨i,hi⟩
      · have el := hp.deg g
        have er := hq.deg g
        have lp := hp.1
        have lq := hq.1
        unfold cf
        rw [coeff_eq_zero_of_natDegree_lt (by omega : p.1.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by omega : p.2.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by omega : q.1.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by omega : q.2.natDegree < i)]
    exact Prod.ext (Polynomial.ext fun i => congrArg Prod.fst (ec i))
      (Polynomial.ext fun i => congrArg Prod.snd (ec i))

-- Transport along intervals on which the derivative never vanishes.
lemma betweenOrd (p : ℝ[X]) {l r t : ℝ} (ht : t ∈ Ioo l r)
    (h : ∀ u ∈ Ioo l r, p.derivative.eval u ≠ 0) :
    p.eval t ∈ uIoo (p.eval l) (p.eval r) := by
  have hc : ContinuousOn (fun x : ℝ => p.derivative.eval x) (Ioo l r) :=
    p.derivative.continuousOn
  have hl := left_mem_Icc.mpr (ht.1.trans ht.2).le
  have hr := right_mem_Icc.mpr (ht.1.trans ht.2).le
  have hm := Ioo_subset_Icc_self ht
  rcases (h t ht).lt_or_gt with hn|hn
  · have ha : StrictAntiOn (fun x => p.eval x) (Icc l r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) p.continuousOn
      rw [interior_Icc]
      intro u hu
      rw [p.deriv]
      by_contra! he
      obtain ⟨v,hv,hz⟩ := isPreconnected_Ioo.intermediate_value ht hu hc
        (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,he⟩)
      exact h v hv hz
    exact mem_uIoo_of_gt (ha hm hr ht.2) (ha hl hm ht.1)
  · have ha : StrictMonoOn (fun x => p.eval x) (Icc l r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuousOn
      rw [interior_Icc]
      intro u hu
      rw [p.deriv]
      by_contra! he
      obtain ⟨v,hv,hz⟩ := isPreconnected_Ioo.intermediate_value hu ht hc
        (show (0:ℝ) ∈ Icc _ _ from ⟨he,hn.le⟩)
      exact h v hv hz
    exact mem_uIoo_of_lt (ha hl hm ht.1) (ha hm hr ht.2)

lemma betweenP (p : ℝ[X]) {l r t : ℝ} (ht : t ∈ uIoo l r)
    (h : ∀ u ∈ uIoo l r, p.derivative.eval u ≠ 0) :
    p.eval t ∈ uIoo (p.eval l) (p.eval r) := by
  rcases le_total l r with e|e
  · rw [uIoo_of_le e] at ht h
    exact betweenOrd p ht h
  · rw [uIoo_of_ge e] at ht h
    rw [uIoo_comm]
    exact betweenOrd p ht h

lemma iv (p : ℝ[X]) {l r t : ℝ} (ht : t ∈ uIoo (p.eval l) (p.eval r)) :
    ∃ u ∈ uIoo l r, p.eval u = t := by
  obtain ⟨u,hu,he⟩ := intermediate_value_uIcc
    (show ContinuousOn (fun x => p.eval x) (uIcc l r) from p.continuousOn)
    (uIoo_subset_uIcc_self ht)
  refine ⟨u,?_,he⟩
  have h1 : u ≠ l := by rintro rfl; rw [← he] at ht; exact left_notMem_uIoo ht
  have h2 : u ≠ r := by rintro rfl; rw [← he] at ht; exact right_notMem_uIoo ht
  simp only [uIcc,uIoo,mem_Icc,mem_Ioo,inf_le_iff,le_sup_iff,inf_lt_iff,lt_sup_iff] at hu ⊢
  grind

lemma sameInside {l r a b : ℝ} (hl : Same l a) (hr : Same r b)
    (hx : x ∈ uIoo l r) (hy : y ∈ uIoo a b) (hn : (0:ℝ) ∉ uIoo l r) :
    Same x y := by
  simp only [Same,uIoo,mem_Ioo,inf_lt_iff,lt_sup_iff] at *
  grind

lemma chooseInside {l r a b : ℝ} (hl : Same l a) (hr : Same r b)
    (hx : x ∈ uIoo l r) (hne : a ≠ b) : ∃ y ∈ uIoo a b, Same x y := by
  by_cases hn : (0:ℝ) ∈ uIoo l r
  · have ht : (0:ℝ) ∈ uIoo a b := by
      simp only [Same,uIoo,mem_Ioo,inf_lt_iff,lt_sup_iff] at *
      grind
    rcases lt_trichotomy x 0 with h|h|h
    · obtain ⟨y,h1,h2⟩ := exists_between ht.1
      exact ⟨y,⟨h1,h2.trans ht.2⟩,iff_of_true h h2,iff_of_false h.ne h2.ne⟩
    · exact ⟨0,ht,by subst x; exact ⟨Iff.rfl,Iff.rfl⟩⟩
    · obtain ⟨y,h1,h2⟩ := exists_between ht.2
      exact ⟨y,⟨ht.1.trans h1,h2⟩,iff_of_false h.not_gt h1.not_gt,iff_of_false h.ne' h1.ne'⟩
  obtain ⟨y,hy⟩ := nonempty_uIoo.mpr hne
  exact ⟨y,hy,sameInside hl hr hx hy hn⟩

def Moves (S : Set P) := ∀ x ∈ Ioo (-1:ℝ) 1, ∃ y ∈ Ioo (-1:ℝ) 1, ∀ q ∈ S, Match q x y
def Roots (S : Set P) := {x : ℝ | ∃ q ∈ S, 0 < q.1.natDegree ∧ q.1.eval x = 0}

variable {S : Set P}

lemma finiteRoots (h : S.Finite) : (Roots S).Finite := by
  have h' : {q ∈ S | 0 < q.1.natDegree}.Finite := h.sep _
  apply (h'.biUnion (t := fun q => {x : ℝ | q.1.IsRoot x}) (fun q hq =>
    finite_setOfPred_isRoot (by intro he; have := hq.2; simp [he] at this))).subset
  rintro x ⟨q,hq,hn,hx⟩
  exact mem_iUnion₂.mpr ⟨q,⟨hq,hn⟩,hx⟩

lemma noDer {l r : ℝ} (hn : ∀ t ∈ uIoo l r, t ∉ Roots S)
    (hp : 0 < p.1.natDegree) (hd : der p ∈ S) :
    ∀ t ∈ uIoo l r, p.1.derivative.eval t ≠ 0 := by
  intro t ht he
  by_cases e : p.1.derivative.natDegree = 0
  · have hz : p.1.derivative = 0 := by
      rw [eq_C_of_natDegree_eq_zero e] at he ⊢
      simpa using he
    exact hp.ne' (Polynomial.derivative_eq_zero.mp hz)
  exact hn t ht ⟨der p,hd,Nat.pos_of_ne_zero e,he⟩

lemma oldInside (g : Good A (cost D)) (valid : ∀ q ∈ S, Valid A D q)
    (closed : ∀ q ∈ S, 0 < q.1.natDegree → der q ∈ S)
    {l r a b : ℝ} (hx : x ∈ uIoo l r) (hn : ∀ t ∈ uIoo l r, t ∉ Roots S)
    (hl : ∀ q ∈ S, Match q l a) (hr : ∀ q ∈ S, Match q r b) :
    ∀ q ∈ S, ∀ y ∈ uIoo a b, Match q x y := by
  suffices H : ∀ n : ℕ, ∀ q ∈ S, q.1.natDegree ≤ n → ∀ y ∈ uIoo a b, Match q x y from
    fun q hq => H _ q hq le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq hd y hy
    by_cases e : q.1.natDegree = 0
    · have ee := (valid q hq).deg g
      have hm := hl q hq
      unfold Match at hm ⊢
      rw [eq_C_of_natDegree_eq_zero e,eq_C_of_natDegree_eq_zero (ee.trans e),
        eval_C,eval_C] at hm ⊢
      exact hm
    have hp := Nat.pos_of_ne_zero e
    have hs := closed q hq hp
    have dl := noDer hn hp hs
    have dr : ∀ t ∈ uIoo a b, q.2.derivative.eval t ≠ 0 := by
      intro t ht
      have h := ih (der q).1.natDegree
        (lt_of_lt_of_le (natDegree_derivative_lt e) hd) (der q) hs le_rfl t ht
      exact mt h.2.mpr (dl x hx)
    apply sameInside (hl q hq) (hr q hq) (betweenP _ hx dl) (betweenP _ hy dr)
    intro hz
    obtain ⟨t,ht,he⟩ := iv q.1 hz
    exact hn t ht ⟨q,hq,hp,he⟩

lemma adjacent (h : S.Finite) (hx : x ∈ Ioo (-1:ℝ) 1) (he : x ∉ Roots S) :
    ∃ l r : ℝ, x ∈ Ioo l r ∧ -1 ≤ l ∧ r ≤ 1 ∧
      (l = -1 ∨ l ∈ Roots S) ∧ (r = 1 ∨ r ∈ Roots S) ∧
      ∀ t ∈ uIoo l r, t ∉ Roots S := by
  have hf := finiteRoots h
  obtain ⟨l,⟨hl,hlx⟩,hm⟩ := Set.exists_max_image _ id
    ((hf.insert (-1)).inter_of_left (Iio x)) ⟨-1,mem_insert _ _,hx.1⟩
  obtain ⟨r,⟨hr,hxr⟩,hn⟩ := Set.exists_min_image _ id
    ((hf.insert 1).inter_of_left (Ioi x)) ⟨1,mem_insert _ _,hx.2⟩
  change l < x at hlx
  change x < r at hxr
  refine ⟨l,r,⟨hlx,hxr⟩,hm _ ⟨mem_insert _ _,hx.1⟩,hn _ ⟨mem_insert _ _,hx.2⟩,hl,hr,?_⟩
  rw [uIoo_of_lt (hlx.trans hxr)]
  intro t ht ht'
  rcases lt_trichotomy t x with e|e|e
  · exact ht.1.not_ge (hm t ⟨Or.inr ht',e⟩)
  · exact he (e ▸ ht')
  · exact ht.2.not_ge (hn t ⟨Or.inr ht',e⟩)

lemma extendMoves (g : Good A (cost D)) (hp : Valid A D p) (pos : 0 < p.1.natDegree)
    (fin : S.Finite) (valid : ∀ q ∈ S, Valid A D q ∧ q.1.natDegree ≤ p.1.natDegree)
    (low : ∀ q : P, Valid A D q → q.1.natDegree < p.1.natDegree → q ∈ S)
    (old : Moves S) : Moves (insert p S) := by
  have closed (q) (hq : q ∈ S) (h : 0 < q.1.natDegree) : der q ∈ S :=
    low _ ((valid q hq).1.diff h g)
      (lt_of_lt_of_le (natDegree_derivative_lt h.ne') (valid q hq).2)
  have hd := low (der p) (hp.diff pos g) (natDegree_derivative_lt pos.ne')
  have onRoot (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (he : t ∈ Roots S) :
      ∃ u ∈ Ioo (-1:ℝ) 1, (∀ q ∈ S, Match q t u) ∧ Match p t u := by
    obtain ⟨q,hq,hn,ex⟩ := he
    obtain ⟨u,hu,hm⟩ := old t ht
    obtain ⟨hv,hle⟩ := valid q hq
    have hc : cap D p.1.natDegree ≤ cap D q.1.natDegree :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hle D)) _
    refine ⟨u,hu,hm,atRoot g hv hn ex ((hm q hq).2.mp ex) ?_ D (hp.2.up hc) hp.1 le_rfl le_rfl⟩
    exact fun r h e => hm _ (low r h (e.trans_le hle))
  intro x hx
  by_cases he : x ∈ Roots S
  · obtain ⟨u,hu,hm,ht⟩ := onRoot x hx he
    exact ⟨u,hu,by rintro q (rfl|hq); exact ht; exact hm q hq⟩
  obtain ⟨l,r,hx',hl,hr,el,er,hn⟩ := adjacent fin hx he
  have hlr := hx'.1.trans hx'.2
  have endpoint (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (he : t = -1 ∨ t = 1 ∨ t ∈ Roots S) :
      ∃ u ∈ Icc (-1:ℝ) 1, (t = -1 ↔ u = -1) ∧ (t = 1 ↔ u = 1) ∧
        (∀ q ∈ S, Match q t u) ∧ Match p t u := by
    by_cases hb : t = -1 ∨ t = 1
    · exact ⟨t,ht,Iff.rfl,Iff.rfl,fun q hq => (valid q hq).1.ends g hb,hp.ends g hb⟩
    have hi : t ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (by grind),lt_of_le_of_ne ht.2 (by grind)⟩
    obtain ⟨u,hu,hm,hp'⟩ := onRoot t hi (by tauto)
    exact ⟨u,Ioo_subset_Icc_self hu,iff_of_false hi.1.ne' hu.1.ne',
      iff_of_false hi.2.ne hu.2.ne,hm,hp'⟩
  obtain ⟨a,ha,ea,_,ma,pa⟩ := endpoint l ⟨hl,hlr.le.trans hr⟩ (by tauto)
  obtain ⟨b,hb,eb,_,mb,pb⟩ := endpoint r ⟨hl.trans hlr.le,hr⟩ (by tauto)
  have xu : x ∈ uIoo l r := Ioo_subset_uIoo hx'
  have ab : a ≠ b := by
    rintro rfl
    rcases el with e|⟨q,hq,hpos,heq⟩
    · exact hlr.ne (e.trans (eb.mpr (ea.mp e)).symm)
    have eqr := (mb q hq).2.mpr ((ma q hq).2.mp heq)
    have hh := betweenP q.1 xu (noDer hn hpos (closed q hq hpos))
    rw [heq,eqr,uIoo_self] at hh
    exact hh
  have inside := oldInside g (fun q hq => (valid q hq).1) closed xu hn ma mb
  have dl := noDer hn pos hd
  have dr : ∀ t ∈ uIoo a b, p.2.derivative.eval t ≠ 0 :=
    fun t ht => mt (inside _ hd t ht).2.mpr (dl x xu)
  obtain ⟨u,hu⟩ := nonempty_uIoo.mpr ab
  have ne := nonempty_uIoo.mp (show (uIoo (p.2.eval a) (p.2.eval b)).Nonempty from
    ⟨_,betweenP p.2 hu dr⟩)
  obtain ⟨t,ht,hs⟩ := chooseInside pa pb (betweenP p.1 xu dl) ne
  obtain ⟨y,hy,rfl⟩ := iv p.2 ht
  refine ⟨y,uIoo_subset_Ioo ha hb hy,?_⟩
  rintro q (rfl|hq)
  · exact hs
  · exact inside _ hq y hy

def pool (A : Set B) (D n : ℕ) := {p : P | Valid A D p ∧ p.1.natDegree ≤ n}

lemma movePool (h : A.Finite) (g : Good A (cost D)) (n : ℕ) : Moves (pool A D n) := by
  induction n with
  | zero =>
    intro x hx
    refine ⟨x,hx,?_⟩
    rintro p ⟨hp,hn⟩
    have el := Nat.eq_zero_of_le_zero hn
    have er := (hp.deg g).trans el
    have hs : Same (p.1.coeff 0) (p.2.coeff 0) := g _ (grow A (cap_le _ _) (hp.2 0))
    unfold Match
    rw [eq_C_of_natDegree_eq_zero el,eq_C_of_natDegree_eq_zero er,eval_C,eval_C]
    exact hs
  | succ n ih =>
    let top := {p : P | Valid A D p ∧ p.1.natDegree = n+1}
    have hf := finitePool h g
    have ht : top.Finite := hf.subset fun _ hp => hp.1
    have eq : pool A D (n+1) = top ∪ pool A D n := by
      ext p
      simp only [pool,top,mem_ofPred_eq,mem_union]
      grind
    rw [eq]
    suffices H : ∀ s : Set P, s.Finite → s ⊆ top → Moves (s ∪ pool A D n) from H top ht Subset.rfl
    intro s fs
    induction s,fs using Set.Finite.induction_on with
    | empty => intro; simpa using ih
    | @insert p s hps fs ihs =>
      intro sub
      have hp : Valid A D p ∧ p.1.natDegree = n+1 := sub (mem_insert _ _)
      have hs : s ⊆ top := fun _ hq => sub (Or.inr hq)
      rw [insert_union]
      refine extendMoves g hp.1 (by rw [hp.2]; omega)
        (fs.union (hf.subset (fun _ hq => hq.1))) ?_ ?_ (ihs hs)
      · rintro q (hq|hq)
        · exact ⟨(hs hq).1,((hs hq).2.trans hp.2.symm).le⟩
        · exact ⟨hq.1,hq.2.trans (by rw [hp.2]; omega)⟩
      · intro q hq e
        rw [hp.2] at e
        exact Or.inr ⟨hq,Nat.le_of_lt_succ e⟩

-- A single new generator can be lifted to bounded univariate polynomials.
def bump (n : ℕ) := 4*n + 4
def height (n : ℕ) := bump^[n] 1
lemma height_s (n : ℕ) : height (n+1) = 4*height n+4 := by
  rw [height,Function.iterate_succ_apply']; rfl

def Small (A : Set B) (d : ℕ) (p : P) :=
  p.1.natDegree ≤ d ∧ p.2.natDegree ≤ d ∧ Co A d p

lemma sumG {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i, (f i,g i) ∈ gen A n) :
    ((∑ i ∈ s, f i),(∑ i ∈ s, g i)) ∈ gen A (n+s.card) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.card_empty,add_zero]; exact gz _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,← add_assoc]
    exact ga (grow A (Nat.le_add_right n _) (h i)) ih

lemma Small.mul (hp : Small A d p) (hq : Small A d q) :
    Small A (4*d+4) (p*q) := by
  have el : (p.1*q.1).natDegree ≤ d+d := natDegree_mul_le_of_le hp.1 hq.1
  have er : (p.2*q.2).natDegree ≤ d+d := natDegree_mul_le_of_le hp.2.1 hq.2.1
  refine ⟨el.trans (by omega),er.trans (by omega),fun i => ?_⟩
  change ((p.1*q.1).coeff i,(p.2*q.2).coeff i) ∈ _
  by_cases e : d+d < i
  · rw [coeff_eq_zero_of_natDegree_lt (el.trans_lt e),
      coeff_eq_zero_of_natDegree_lt (er.trans_lt e)]
    exact gz _ _
  rw [coeff_mul,coeff_mul]
  refine grow A (show d+1+(Finset.HasAntidiagonal.antidiagonal i).card ≤ 4*d+4 by
    rw [Finset.Nat.card_antidiagonal]; omega) ?_
  exact sumG _ _ _ fun a => gm (hp.2.2 a.1) (hq.2.2 a.2)

lemma liftG (ha : a ∈ gen (insert (x,y) A) n) :
    ∃ p : P, Small A (height n) p ∧ val p x y = a := by
  refine gen_ind (A := insert (x,y) A)
    (R := fun k c => ∃ p : P, Small A (height k) p ∧ val p x y = c)
    ?_ ?_ ?_ ?_ ?_ n a ha
  · intro c hc
    change c ∈ insert (x,y) A ∪ {0,1} at hc
    by_cases he : c = (x,y)
    · subst c
      refine ⟨(X,X),⟨by change (X : ℝ[X]).natDegree ≤ 1; simp,
        by change (X : ℝ[X]).natDegree ≤ 1; simp,fun i => ?_⟩,by simp [val]⟩
      simp only [cf,coeff_X]
      split <;> first | exact go _ _ | exact gz _ _
    have h : c ∈ gen A 0 := by
      rw [gen]
      rcases hc with (e|h)|h
      · exact (he e).elim
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨(C c.1,C c.2),⟨by simp,by simp,fun i => ?_⟩,by simp [val]⟩
    simp only [cf,coeff_C]
    split
    · exact grow A (Nat.zero_le _) h
    · exact gz _ _
  · rintro k c ⟨p,⟨hl,hr,hp⟩,he⟩
    rw [height_s]
    exact ⟨p,⟨hl.trans (by omega),hr.trans (by omega),hp.up (by omega)⟩,he⟩
  · rintro k a b ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    rw [height_s]
    refine ⟨p+q,⟨(natDegree_add_le _ _).trans (max_le hp.1 hq.1 |>.trans (by omega)),
      (natDegree_add_le _ _).trans (max_le hp.2.1 hq.2.1 |>.trans (by omega)),fun i => ?_⟩,
      by ext <;> simp [val]⟩
    change ((p.1+q.1).coeff i,(p.2+q.2).coeff i) ∈ _
    rw [coeff_add,coeff_add]
    exact grow A (show height k+1 ≤ 4*height k+4 by omega) (ga (hp.2.2 i) (hq.2.2 i))
  · rintro k a b ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    rw [height_s]
    refine ⟨p-q,⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1 |>.trans (by omega)),
      (natDegree_sub_le _ _).trans (max_le hp.2.1 hq.2.1 |>.trans (by omega)),fun i => ?_⟩,
      by ext <;> simp [val]⟩
    change ((p.1-q.1).coeff i,(p.2-q.2).coeff i) ∈ _
    rw [coeff_sub,coeff_sub]
    exact grow A (show height k+1 ≤ 4*height k+4 by omega) (gs (hp.2.2 i) (hq.2.2 i))
  · rintro k a b ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    rw [height_s]
    exact ⟨p*q,hp.mul hq,by ext <;> simp [val]⟩

def step (n : ℕ) := cost (height n) + n

lemma extend (hf : A.Finite) (g : Good A (step n)) (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ y, Good (insert (x,y) A) n := by
  obtain ⟨y,_,hy⟩ := movePool hf (g.down (Nat.le_add_right _ n)) (height n) x hx
  refine ⟨y,?_⟩
  intro a ha
  obtain ⟨p,hp,rfl⟩ := liftG ha
  exact hy p ⟨⟨hp.1,hp.2.2.up (by unfold cap; omega)⟩,hp.1⟩

-- An arbitrary real is a quotient of two bounded generators.
def Fr (A : Set B) (n : ℕ) (x y : ℝ) :=
  ∃ a b : B, a ∈ gen A n ∧ b ∈ gen A n ∧ b.1 ≠ 0 ∧ b.2 ≠ 0 ∧
    x = a.1 / b.1 ∧ y = a.2 / b.2

lemma atom (h : (x,y) ∈ gen A n) : Fr A n x y :=
  ⟨(x,y),1,h,go _ _,one_ne_zero,one_ne_zero,(div_one _).symm,(div_one _).symm⟩

lemma Fr.up (h : Fr A n x y) (e : n ≤ m) : Fr A m x y := by
  obtain ⟨a,b,ha,hb,r⟩ := h
  exact ⟨a,b,grow A e ha,grow A e hb,r⟩

lemma Fr.more (h : Fr A 0 x y) (e : A ⊆ T) : Fr T 0 x y := by
  obtain ⟨a,b,ha,hb,r⟩ := h
  have he : gen A 0 ⊆ gen T 0 := union_subset_union e Subset.rfl
  exact ⟨a,b,he ha,he hb,r⟩

lemma Fr.add (h : Fr A n x y) (h' : Fr A n z w) : Fr A (n+2) (x+z) (y+w) := by
  obtain ⟨a,b,ha,hb,h1,h2,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,hd,h3,h4,rfl,rfl⟩ := h'
  exact ⟨_,_,ga (gm ha hd) (gm hb hc),grow A (Nat.le_succ _) (gm hb hd),
    mul_ne_zero h1 h3,mul_ne_zero h2 h4,div_add_div _ _ h1 h3,div_add_div _ _ h2 h4⟩

lemma Fr.sub (h : Fr A n x y) (h' : Fr A n z w) : Fr A (n+2) (x-z) (y-w) := by
  obtain ⟨a,b,ha,hb,h1,h2,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,hd,h3,h4,rfl,rfl⟩ := h'
  exact ⟨_,_,gs (gm ha hd) (gm hb hc),grow A (Nat.le_succ _) (gm hb hd),
    mul_ne_zero h1 h3,mul_ne_zero h2 h4,div_sub_div _ _ h1 h3,div_sub_div _ _ h2 h4⟩

lemma Fr.mul (h : Fr A n x y) (h' : Fr A n z w) : Fr A (n+2) (x*z) (y*w) := by
  obtain ⟨a,b,ha,hb,h1,h2,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,hd,h3,h4,rfl,rfl⟩ := h'
  exact ⟨_,_,grow A (Nat.le_succ _) (gm ha hc),grow A (Nat.le_succ _) (gm hb hd),
    mul_ne_zero h1 h3,mul_ne_zero h2 h4,div_mul_div_comm _ _ _ _,div_mul_div_comm _ _ _ _⟩

lemma Fr.sign (h : Fr A n x y) (g : Good A n) : Same x y := by
  obtain ⟨a,b,ha,hb,h1,h2,rfl,rfl⟩ := h
  apply (g _ hb).cancel h1
  rw [mul_div_cancel₀ _ h1,mul_div_cancel₀ _ h2]
  exact g _ ha

lemma Fr.div (h : Fr A n x y) (h' : Fr A n z w) (g : Good A n) :
    Fr A (n+2) (x/z) (y/w) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply h.mul
  obtain ⟨a,b,ha,hb,h1,h2,rfl,rfl⟩ := h'
  rw [inv_div,inv_div]
  by_cases e : a.1 = 0
  · rw [e,(g _ ha).2.mp e,div_zero,div_zero]
    exact atom (gz _ _)
  exact ⟨b,a,hb,ha,e,mt (g _ ha).2.mpr e,rfl,rfl⟩

lemma Fr.cmp (h : Fr A n x y) (h' : Fr A n z w) (g : Good A (n+2)) :
    (x < z ↔ y < w) ∧ (x = z ↔ y = w) := by
  simpa only [Same,sub_neg,sub_eq_zero] using (h.sub h').sign g

def swapSet (A : Set B) := Prod.swap '' A

lemma flipG (g : Good A n) : Good (swapSet A) n := by
  have hm : ∀ k a, a ∈ gen (swapSet A) k → a.swap ∈ gen A k := by
    apply gen_ind (R := fun k a => a.swap ∈ gen A k)
    · rintro a (⟨b,hb,rfl⟩|rfl|h)
      · exact Or.inl hb
      · exact gz _ _
      · rw [mem_singleton_iff] at h
        subst a
        exact go _ _
    · exact fun k _ h => grow A (Nat.le_succ k) h
    · exact fun _ _ _ h l => ga h l
    · exact fun _ _ _ h l => gs h l
    · exact fun _ _ _ h l => gm h l
  exact fun a ha => (g _ (hm n a ha)).rev

lemma Fr.flip (h : Fr A 0 x y) : Fr (swapSet A) 0 y x := by
  have hm : ∀ a ∈ gen A 0, a.swap ∈ gen (swapSet A) 0 := by
    rintro a (h|rfl|h)
    · exact Or.inl ⟨a,h,rfl⟩
    · exact gz _ _
    · rw [mem_singleton_iff] at h
      subst a
      exact go _ _
  obtain ⟨a,b,ha,hb,h1,h2,he,hf⟩ := h
  exact ⟨_,_,hm _ ha,hm _ hb,h2,h1,hf,he⟩

def realStep (n : ℕ) := step (step n)
lemma moreReal (hf : A.Finite) (g : Good A (realStep n)) (x : ℝ) :
    ∃ T : Set B, A ⊆ T ∧ T.Finite ∧ Good T n ∧ ∃ y, Fr T 0 x y := by
  let b := |x| + 2
  have hb : 0 < b := by unfold b; positivity
  have h1 : x/b ∈ Ioo (-1:ℝ) 1 := by
    rw [mem_Ioo,lt_div_iff₀ hb,div_lt_iff₀ hb]
    unfold b
    constructor <;> linarith [le_abs_self x, neg_le_abs x]
  have h2 : 1/b ∈ Ioo (-1:ℝ) 1 := by
    rw [mem_Ioo,lt_div_iff₀ hb,div_lt_iff₀ hb]
    unfold b
    constructor <;> linarith [abs_nonneg x]
  obtain ⟨u,gu⟩ := extend (n := step n) hf g h1
  obtain ⟨v,gv⟩ := extend (n := n) (hf.insert _) gu h2
  let T := insert (1/b,v) (insert (x/b,u) A)
  have hd : (1/b,v) ∈ gen T 0 := Or.inl (mem_insert _ _)
  have ne : 1/b ≠ 0 := by positivity
  exact ⟨T,fun _ h => Or.inr (Or.inr h),(hf.insert _).insert _,gv,u/v,
    (x/b,u),(1/b,v),Or.inl (Or.inr (mem_insert _ _)),hd,ne,
    mt (gv _ (grow T (Nat.zero_le _) hd)).2.mpr ne,by dsimp; field_simp,rfl⟩

def Rel (A : Set B) (z w : ℂ) := Fr A 0 z.re w.re ∧ Fr A 0 z.im w.im
def cstep (n : ℕ) := realStep (realStep n)

lemma Rel.more {u v : ℂ} (h : Rel A u v) (e : A ⊆ T) : Rel T u v :=
  ⟨h.1.more e,h.2.more e⟩
lemma Rel.flip {u v : ℂ} (h : Rel A u v) : Rel (swapSet A) v u :=
  ⟨h.1.flip,h.2.flip⟩

lemma moreVec (hf : A.Finite) (g : Good A (cstep^[k] n)) (v : Fin k → ℂ) :
    ∃ T : Set B, A ⊆ T ∧ T.Finite ∧ Good T n ∧ ∃ w : Fin k → ℂ, ∀ i, Rel T (v i) (w i) := by
  induction k generalizing A with
  | zero => exact ⟨A,Subset.rfl,hf,g,0,fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at g
    obtain ⟨S,es,fs,gs,r,hr⟩ := moreReal (n := realStep (cstep^[k] n)) hf g (v 0).re
    obtain ⟨U,eu,fu,gu,t,ht⟩ := moreReal (n := cstep^[k] n) fs gs (v 0).im
    obtain ⟨T,et,ft,gt,w,hw⟩ := ih fu gu (fun i => v i.succ)
    refine ⟨T,es.trans (eu.trans et),ft,gt,Fin.cons (⟨r,t⟩ : ℂ) w,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact ⟨hr.more (eu.trans et),ht.more et⟩
    | succ i => rw [Fin.cons_succ]; exact hw i

lemma step_ge (n : ℕ) : n ≤ step n := Nat.le_add_left _ _
lemma cs_ge : id ≤ cstep :=
  fun n => (step_ge n).trans ((step_ge _).trans ((step_ge _).trans (step_ge _)))
lemma many_ge (k n : ℕ) : n ≤ cstep^[k] n :=
  Function.monotone_iterate_of_id_le cs_ge (Nat.zero_le k) n

abbrev V (n : ℕ) := Fin n → ℕ × ℕ

def Vert (A : Set B) (v : V n) :=
  ∀ i, Fr A 0 (v i).1 (v i).1 ∧ Fr A 0 (v i).2 (v i).2

lemma Vert.more {v : V n} (h : Vert A v) (e : A ⊆ T) : Vert T v :=
  fun i => ⟨(h i).1.more e,(h i).2.more e⟩
lemma Vert.flip {v : V n} (h : Vert A v) : Vert (swapSet A) v :=
  fun i => ⟨(h i).1.flip,(h i).2.flip⟩

def cell (v : V n) : Set ℂ :=
  let X (i : Fin n) : ℝ := (v i).1
  let Y (i : Fin n) : ℝ := (v i).2
  let D (z : ℂ) (i : Fin n) :=
    let j := finRotate n i
    z.re - X i - (X j - X i) / (Y j - Y i) * (z.im - Y i)
  {z : ℂ | (∀ i, z.im ≠ Y i ∧ D z i ≠ 0) ∧
    Odd {i | (¬ (z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}.ncard}

def Fits (v : V n) (q : Fin k → ℂ) :=
  ∃ r : Fin k → ℂ × ℂ, ∀ i, ‖(r i).1‖ = 1 ∧
    (r i).1 * q i + (r i).2 ∈ cell v ∧
    ∀ j, (r j).1 * q i + (r j).2 ∈ cell v → r j = r i

lemma cellIff {v : V n} (hv : Vert A v) (g : Good A 16) {u t : ℂ}
    (hx : Fr A 6 u.re t.re) (hy : Fr A 6 u.im t.im) :
    u ∈ cell v ↔ t ∈ cell v := by
  let X (i : Fin n) : ℝ := (v i).1
  let Y (i : Fin n) : ℝ := (v i).2
  let D (z : ℂ) (i : Fin n) :=
    let j := finRotate n i
    z.re - X i - (X j - X i) / (Y j - Y i) * (z.im - Y i)
  have ex (i) : Fr A 6 (X i) (X i) := (hv i).1.up (by decide)
  have ey (i) : Fr A 6 (Y i) (Y i) := (hv i).2.up (by decide)
  have ed (i) : Fr A 12 (D u i) (D t i) := by
    let j := finRotate n i
    -- Form the slope at depth four from the original coordinates.
    have hh' := ((hv j).1.sub (hv i).1).div ((hv j).2.sub (hv i).2) (g.down (by decide))
    exact ((hx.sub (ex i)).up (by decide : 8 ≤ 10)).sub
      ((hh'.up (by decide : 4 ≤ 8)).mul (hy.sub (ey i)))
  have cy (i) := hy.cmp (ey i) (g.down (by decide))
  have cd (i) := (ed i).sign (g.down (by decide))
  let hits (z : ℂ) := {i | (¬ (z.im < Y i ↔ z.im < Y (finRotate n i))) ∧ D z i < 0}
  have hh : hits u = hits t := by
    ext i
    simp only [hits,mem_ofPred_eq,(cy i).1,(cy (finRotate n i)).1,(cd i).1]
  change ((∀ i, u.im ≠ Y i ∧ D u i ≠ 0) ∧ Odd (hits u).ncard) ↔
    ((∀ i, t.im ≠ Y i ∧ D t i ≠ 0) ∧ Odd (hits t).ncard)
  rw [hh]
  exact and_congr (forall_congr' fun i =>
    and_congr (not_congr (cy i).2) (not_congr (cd i).2)) Iff.rfl

lemma hitIff {v : V n} (hv : Vert A v) (g : Good A 16) {a b c d e f : ℂ}
    (ha : Rel A a b) (hc : Rel A c d) (he : Rel A e f) :
    a*c+e ∈ cell v ↔ b*d+f ∈ cell v := by
  apply cellIff hv g
  · exact ((ha.1.mul hc.1).sub (ha.2.mul hc.2)).add (he.1.up (by decide))
  · exact ((ha.1.mul hc.2).add (ha.2.mul hc.1)).add (he.2.up (by decide))

lemma unitIff (g : Good A 16) {a b : ℂ} (ha : Rel A a b) : ‖a‖ = 1 ↔ ‖b‖ = 1 := by
  have unit (t : ℂ) : ‖t‖ = 1 ↔ t.re*t.re + t.im*t.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [norm_nonneg t]
  rw [unit,unit]
  exact (((ha.1.mul ha.1).add (ha.2.mul ha.2)).cmp (atom (go _ _))
    (g.down (by decide))).2

lemma relEq (g : Good A 16) {a b c d : ℂ} (ha : Rel A a b) (hc : Rel A c d)
    (e : a = c) : b = d :=
  Complex.ext ((ha.1.cmp hc.1 (g.down (by decide))).2.mp (congrArg Complex.re e))
    ((ha.2.cmp hc.2 (g.down (by decide))).2.mp (congrArg Complex.im e))

lemma fitTransfer {v : V n} {q w : Fin k → ℂ} (hf : A.Finite)
    (g : Good A (cstep^[k] (cstep^[k] 16))) (hv : Vert A v)
    (hq : ∀ i, Rel A (q i) (w i)) (h : Fits v q) : Fits v w := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨S,es,fs,gs,a,ha⟩ := moreVec (n := cstep^[k] 16) hf g (fun i => (r i).1)
  obtain ⟨T,et,_,gt,b,hb⟩ := moreVec (n := 16) fs gs (fun i => (r i).2)
  have hh (i j) := hitIff (hv.more (es.trans et)) gt ((ha j).more et)
    ((hq i).more (es.trans et)) (hb j)
  refine ⟨fun i => (a i,b i),fun i => ⟨(unitIff gt ((ha i).more et)).mp (hr i).1,
    (hh i i).mp (hr i).2.1,?_⟩⟩
  intro j hj
  have he := (hr i).2.2 j ((hh i j).mpr hj)
  exact Prod.ext (relEq gt ((ha j).more et) ((ha i).more et) (congrArg Prod.fst he))
    (relEq gt (hb j) (hb i) (congrArg Prod.snd he))

def Close (ε x y : ℝ) := x-y < ε ∧ y-x < ε
def Box (ε : ℝ) (x y : ℂ) := Close ε x.re y.re ∧ Close ε x.im y.im
def Short (ε : ℝ) (x : ℝ) := -1 < ε*x ∧ ε*x < 1
def Fail (v : V n) (k : ℕ) (ε : ℝ) :=
  ∃ x : Fin k → ℂ, (∀ i, Short ε (x i).re ∧ Short ε (x i).im) ∧
    ∀ q : Fin k → ℂ, (∀ i, Box ε (q i) (x i)) → ¬ Fits v q

lemma shortMove (g : Good A 16) (he : Fr A 0 x y) (ht : Fr A 0 z w)
    (h : Short x z) : Short y w := by
  have hn : Fr A 2 (-1) (-1) := by
    simpa only [zero_sub] using
      (atom (show ((0:ℝ),0) ∈ gen A 0 from gz _ _)).sub
        (atom (show ((1:ℝ),1) ∈ gen A 0 from go _ _))
  exact ⟨(hn.cmp (he.mul ht) (g.down (by decide))).1.mp h.1,
    ((he.mul ht).cmp (atom (go _ _)) (g.down (by decide))).1.mp h.2⟩

lemma closeMove (g : Good A 16) {r s : ℝ} (he : Fr A 0 r s)
    (ha : Fr A 0 x y) (hb : Fr A 0 z w) (h : Close r x z) : Close s y w :=
  ⟨((ha.sub hb).cmp (he.up (by decide)) (g.down (by decide))).1.mp h.1,
    ((hb.sub ha).cmp (he.up (by decide)) (g.down (by decide))).1.mp h.2⟩

def budget (b : ℕ) := cstep^[4*b] 16

lemma failMove {v : V n} {b : ℕ} (hk : k ≤ b) (hf : A.Finite) (g : Good A (budget b))
    (hv : Vert A v) (he : Fr A 0 x y) (h : Fail v k x) : Fail v k y := by
  obtain ⟨u,hu,hn⟩ := h
  have gg := g.down (show cstep^[k+(k+(k+k))] 16 ≤ budget b from
    Function.monotone_iterate_of_id_le cs_ge (by omega : k+(k+(k+k)) ≤ 4*b) 16)
  rw [Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply] at gg
  let m := cstep^[k] (cstep^[k] 16)
  obtain ⟨S,es,fs,gs,w,hw⟩ := moreVec (n := cstep^[k] m) hf gg u
  have le : 16 ≤ m := (many_ge k 16).trans (many_ge k _)
  have g1 := gs.down (le.trans (many_ge k m))
  refine ⟨w,fun i => ⟨shortMove g1 (he.more es) (hw i).1 (hu i).1,
    shortMove g1 (he.more es) (hw i).2 (hu i).2⟩,?_⟩
  intro q hq fit
  obtain ⟨T,et,ft,gt,p,hp⟩ := moreVec (n := m) (fs.image Prod.swap) (flipG gs) q
  refine hn p ?_ (fitTransfer ft gt ((hv.more es).flip.more et) hp fit)
  intro i
  have e := ((he.more es).flip.more et)
  have f := (hw i).flip.more et
  exact ⟨closeMove (gt.down le) e (hp i).1 f.1 (hq i).1,
    closeMove (gt.down le) e (hp i).2 f.2 (hq i).2⟩

-- Uniform signs just to the right of zero.
def baseSet (M : ℕ) : Set B := (fun i : ℕ => ((i:ℝ),(i:ℝ))) '' Iic M
def swell (m : ℕ) := m+m+m*m+1
def size (M n : ℕ) := swell^[n] (M+1)

lemma size_s (M n : ℕ) : size M (n+1) = size M n + size M n + size M n * size M n + 1 := by
  rw [size,Function.iterate_succ_apply']; rfl

def IntBound (H : ℕ) (x : ℝ) := (∃ z : ℤ, x = z) ∧ |x| ≤ H

lemma integers (M : ℕ) : ∀ n a, a ∈ gen (baseSet M) n →
    a.1 = a.2 ∧ IntBound (size M n) a.1 := by
  apply gen_ind (R := fun n a => a.1 = a.2 ∧ IntBound (size M n) a.1)
  · intro a ha
    change a ∈ baseSet M ∪ {0,1} at ha
    change _ ∧ IntBound (M+1) _
    rcases ha with ⟨i,hi,rfl⟩|h
    · change i ≤ M at hi
      exact ⟨rfl,⟨(i:ℤ),by simp⟩,by
        change |(i:ℝ)| ≤ ((M+1:ℕ):ℝ)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (by omega : i ≤ M+1)⟩
    rcases (show a = 0 ∨ a = 1 from by simpa using h) with rfl|rfl
    · change (0:ℝ) = 0 ∧ IntBound (M+1) (0:ℝ)
      exact ⟨rfl,⟨0,by simp⟩,by rw [abs_zero]; positivity⟩
    · change (1:ℝ) = 1 ∧ IntBound (M+1) (1:ℝ)
      exact ⟨rfl,⟨1,by simp⟩,by rw [abs_one]; exact_mod_cast (by omega : 1 ≤ M+1)⟩
  · rintro n a ⟨e,h,l⟩
    exact ⟨e,h,l.trans (Nat.cast_le.mpr (by rw [size_s]; omega))⟩
  · rintro n a b ⟨e,⟨u,hu⟩,l⟩ ⟨f,⟨v,hv⟩,r⟩
    refine ⟨congrArg₂ (· + ·) e f,⟨u+v,by change a.1+b.1 = _; rw [hu,hv,Int.cast_add]⟩,?_⟩
    apply (abs_add_le a.1 b.1).trans
    apply (add_le_add l r).trans
    rw [← Nat.cast_add,Nat.cast_le,size_s]
    omega
  · rintro n a b ⟨e,⟨u,hu⟩,l⟩ ⟨f,⟨v,hv⟩,r⟩
    refine ⟨congrArg₂ (· - ·) e f,⟨u-v,by change a.1-b.1 = _; rw [hu,hv,Int.cast_sub]⟩,?_⟩
    change |a.1-b.1| ≤ _
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    apply (add_le_add l r).trans
    rw [← Nat.cast_add,Nat.cast_le,size_s]
    omega
  · rintro n a b ⟨e,⟨u,hu⟩,l⟩ ⟨f,⟨v,hv⟩,r⟩
    refine ⟨congrArg₂ (· * ·) e f,⟨u*v,by change a.1*b.1 = _; rw [hu,hv,Int.cast_mul]⟩,?_⟩
    change |a.1*b.1| ≤ _
    rw [abs_mul]
    apply (mul_le_mul l r (abs_nonneg _) (by positivity)).trans
    rw [← Nat.cast_mul,Nat.cast_le,size_s]
    omega

def Tiny (H : ℕ) (x : ℝ) := 0 < x ∧ x < 1/2 ∧ 2*H*x < 1
def Limited (H : ℕ) (p : ℝ[X]) := ∀ i, IntBound H (p.coeff i)

variable {H : ℕ}

lemma tailLimit {p : ℝ[X]} (h : Limited H p) : Limited H p.divX := by
  intro i
  rw [coeff_divX]
  exact h _

lemma smallEval {p : ℝ[X]} (h : Limited H p) (hx : Tiny H x)
    (hd : p.natDegree ≤ d) : |p.eval x| ≤ 2*H := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C]
    linarith [(h 0).2,show (0:ℝ) ≤ H by positivity]
  | succ d ih =>
    have he := ih (tailLimit h) (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    rw [horner]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hx.1]
    have ht := mul_le_mul he hx.2.1.le hx.1.le (by positivity)
    linarith [(h 0).2]

lemma nearConstant {p : ℝ[X]} (h : Limited H p) (hx : Tiny H x) (e : p.coeff 0 ≠ 0) :
    Same (p.eval x) (p.coeff 0) := by
  have le : (1:ℝ) ≤ |p.coeff 0| := by
    obtain ⟨z,hz⟩ := (h 0).1
    rw [hz] at e ⊢
    exact_mod_cast Int.one_le_abs (show z ≠ 0 by exact_mod_cast e)
  have a : |p.divX.eval x * x| < 1 := by
    rw [abs_mul,abs_of_pos hx.1]
    exact (mul_le_mul_of_nonneg_right (smallEval (tailLimit h) hx le_rfl) hx.1.le).trans_lt hx.2.2
  rw [abs_lt] at a
  rw [abs_eq_max_neg,le_max_iff] at le
  rw [horner]
  unfold Same
  grind

lemma tinySigns {p : ℝ[X]} (h : Limited H p) (hx : Tiny H x) (hy : Tiny H y)
    (hd : p.natDegree ≤ d) : Same (p.eval x) (p.eval y) := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C,eval_C]
    exact ⟨Iff.rfl,Iff.rfl⟩
  | succ d ih =>
    by_cases he : p.coeff 0 = 0
    · have hm := ih (tailLimit h) (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
      rw [horner p x,horner p y,he,add_zero,add_zero]
      simpa only [Same,mul_neg_iff,mul_eq_zero,hx.1,hy.1,hx.1.ne',hy.1.ne',
        hx.1.not_gt,hy.1.not_gt,and_true,and_false,or_false,false_or] using hm
    · have a := nearConstant h hx he
      have b := nearConstant h hy he
      exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

lemma initial {M : ℕ} (hx : Tiny (size M (height n)) x)
    (hy : Tiny (size M (height n)) y) :
    Good (insert (x,y) (baseSet M)) n := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := liftG ha
  have hi (i) := integers M _ _ (hp.2.2 i)
  have eq : p.1 = p.2 := Polynomial.ext fun i => (hi i).1
  change Same (p.1.eval x) (p.2.eval y)
  rw [← eq]
  exact tinySigns (fun i => (hi i).2) hx hy hp.1

def den (H : ℕ) := 4*H+4

lemma tinyDen (H : ℕ) : Tiny H (1/(den H:ℝ)) := by
  have e : (den H:ℝ) = 4*H+4 := by simp [den]
  rw [e]
  have h : (0:ℝ) < 4*H+4 := by positivity
  refine ⟨by positivity,(div_lt_iff₀ h).mpr (by linarith),?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ h]
  linarith

def Bad (v : V n) (k : ℕ) := ∃ (x : Fin k → ℂ) (ε : ℝ), 0 < ε ∧
  ∀ q : Fin k → ℂ, (∀ i, dist (q i) (x i) < ε) → ¬ Fits v q

lemma shrink {v : V n} (h : Bad v k) (H : ℕ) : ∃ ε, Tiny H ε ∧ Fail v k ε := by
  obtain ⟨x,r,hr,hn⟩ := h
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => ‖x i‖)).bddAbove
  let L := |M| + 2*H + 3
  have hl : 0 < L := by unfold L; positivity
  let ε := min (1/L) (r/3)
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have hu := (le_div_iff₀ hl).mp (show ε ≤ 1/L from min_le_left _ _)
  have hd (a : ℝ) (ha : a < L) : ε*a < 1 :=
    (mul_lt_mul_of_pos_left ha he).trans_le hu
  have lt : 2 < L := by unfold L; linarith [abs_nonneg M,show (0:ℝ) ≤ H by positivity]
  refine ⟨ε,⟨he,by linarith [hd 2 lt],by
    rw [mul_comm]; apply hd; unfold L; linarith [abs_nonneg M]⟩,x,?_,?_⟩
  · intro i
    have hm : ‖x i‖ ≤ M := hM (mem_range_self i)
    have hs (u : ℝ) (h : |u| ≤ ‖x i‖) : Short ε u := by
      change -1 < ε*u ∧ ε*u < 1
      rw [← abs_lt,abs_mul,abs_of_pos he]
      apply hd
      unfold L
      linarith [le_abs_self M,show (0:ℝ) ≤ H by positivity]
    exact ⟨hs _ (x i).abs_re_le_norm,hs _ (x i).abs_im_le_norm⟩
  · intro q hq
    apply hn q
    intro i
    have hc {a b : ℝ} (h : Close ε a b) : |a-b| < ε :=
      abs_lt.mpr ⟨by linarith [h.2],h.1⟩
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [Complex.sub_re,Complex.sub_im]
    linarith [hc (hq i).1,hc (hq i).2,show ε ≤ r/3 from min_le_right _ _]

-- Round down in both coordinates, using the same denominator.
abbrev Code := (ℕ × ℕ) × (ℕ × ℕ) × ℕ
def point (p : Code) : ℂ :=
  ⟨((p.1.1:ℝ)-p.1.2) / (p.2.2+1:ℝ), ((p.2.1.1:ℝ)-p.2.1.2) / (p.2.2+1:ℝ)⟩
def sample (i : ℕ) := point ((Encodable.decode i).getD 0)
def lim (d : ℕ) := d*d+1
def bound (d : ℕ) :=
  let l := Nat.pair (lim d) (lim d)
  Nat.pair l (Nat.pair l d) + 1

lemma roundCoord (hd : 0 < d) (hx : Short (1/(d:ℝ)) x) :
    ∃ p : ℕ × ℕ, p.1 ≤ lim d ∧ p.2 ≤ lim d ∧
      Close (1/(d:ℝ)) (((p.1:ℝ)-p.2)/d) x := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  unfold Short at hx
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ h,div_lt_iff₀ h] at hx
  let z : ℤ := ⌊x*d⌋
  have a : (z:ℝ) ≤ x*d := Int.floor_le _
  have b : x*d < (z:ℝ)+1 := Int.lt_floor_add_one _
  have e : -((lim d:ℕ):ℤ) ≤ z := by
    have he : -((lim d:ℕ):ℝ) ≤ (z:ℝ) := by
      simp only [lim,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
      linarith [mul_lt_mul_of_pos_right hx.1 h]
    exact_mod_cast he
  have f : z ≤ ((lim d:ℕ):ℤ) := by
    have he : (z:ℝ) ≤ ((lim d:ℕ):ℝ) := by
      simp only [lim,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
      linarith [mul_lt_mul_of_pos_right hx.2 h]
    exact_mod_cast he
  refine ⟨(z.toNat,(-z).toNat),by dsimp; omega,by dsimp; omega,?_⟩
  have hz : (z.toNat:ℝ)-((-z).toNat:ℝ) = (z:ℝ) := by
    exact_mod_cast (show (z.toNat:ℤ)-((-z).toNat:ℤ) = z by omega)
  change Close _ (((z.toNat:ℝ)-((-z).toNat:ℝ))/d) x
  rw [hz]
  unfold Close
  constructor <;> field_simp <;> linarith

lemma pairMono {i j m n : ℕ} (a : i ≤ j) (b : m ≤ n) : Nat.pair i m ≤ Nat.pair j n := by
  have f : StrictMono (fun x => Nat.pair x m) := fun _ _ e => Nat.pair_lt_pair_left _ e
  have g : StrictMono (Nat.pair j) := fun _ _ e => Nat.pair_lt_pair_right _ e
  exact (f.monotone a).trans (g.monotone b)

lemma gridPoint (hd : 0 < d) (z : ℂ) (hx : Short (1/(d:ℝ)) z.re ∧ Short (1/(d:ℝ)) z.im) :
    ∃ i < bound d, Box (1/(d:ℝ)) (sample i) z := by
  obtain ⟨⟨a,b⟩,ha,hb,h1⟩ := roundCoord hd hx.1
  obtain ⟨⟨c,e⟩,hc,he,h2⟩ := roundCoord hd hx.2
  let p : Code := ((a,b),(c,e),d-1)
  refine ⟨Encodable.encode p,?_,?_⟩
  · simp only [p,Encodable.encode_prod_val,Encodable.encode_nat,bound]
    exact Nat.lt_succ_of_le (pairMono (pairMono ha hb)
      (pairMono (pairMono hc he) (Nat.sub_le _ _)))
  · have eq : ((d-1:ℕ):ℝ)+1 = (d:ℝ) := by
      rw [← Nat.cast_add_one,Nat.sub_add_cancel hd]
    simp only [sample,Encodable.encodek,Option.getD_some,p,point,eq,Box]
    exact ⟨h1,h2⟩

def total (v : V n) := ∑ i, ((v i).1 + (v i).2)
def radix (v : V n) (b : ℕ) := den (size (total v) (height (budget b)))
def out (t : V n × ℕ) := bound (radix t.1 t.2)

lemma realize {v : V n} {b : ℕ} (hk : k ≤ b) (h : Bad v k) :
    ∃ a : Fin k → ℕ, (∀ i, a i < out (v,b)) ∧ ¬ Fits v (sample ∘ a) := by
  let M := total v
  let H := size M (height (budget b))
  let d := den H
  obtain ⟨ε,he,hf⟩ := shrink h H
  let A := insert (ε,1/(d:ℝ)) (baseSet M)
  have fin : A.Finite := ((finite_Iic M).image (fun i : ℕ => ((i:ℝ),(i:ℝ)))).insert _
  have g : Good A (budget b) := initial (M := M) he (tinyDen H)
  have hv : Vert A v := by
    have aux (m : ℕ) (hm : m ≤ M) : Fr A 0 m m :=
      atom (Or.inl (Or.inr ⟨m,hm,rfl⟩) : ((m:ℝ),(m:ℝ)) ∈ gen A 0)
    intro i
    have le : (v i).1 + (v i).2 ≤ M :=
      Finset.single_le_sum (f := fun i => (v i).1+(v i).2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    exact ⟨aux _ (by omega),aux _ (by omega)⟩
  have ha : Fr A 0 ε (1/(d:ℝ)) := atom (Or.inl (mem_insert _ _))
  obtain ⟨x,hx,hn⟩ := failMove hk fin g hv ha hf
  have hd : 0 < d := by unfold d den; omega
  choose a h1 h2 using fun i => gridPoint hd (x i) (hx i)
  exact ⟨a,h1,hn _ h2⟩

-- All iteration counts depend only on the input and the given size bound.
lemma pr_height : Primrec height := by
  have h : Primrec bump :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 4)
  exact Primrec.nat_iterate (h := fun _ : ℕ => bump) Primrec.id (Primrec.const 1)
    (h.comp₂ Primrec₂.right)

lemma pr_cost : Primrec cost := by
  have hi : Primrec (fun x : ℕ => x+1) := Primrec.nat_add.comp Primrec.id (Primrec.const _)
  have hc : Primrec (fun x => cap x 0) :=
    Primrec.nat_add.comp hi (Primrec.nat_mul.comp
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 0))
      (Primrec.nat_mul.comp (Primrec.const 4) hi))
  exact Primrec.nat_add.comp hc (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

lemma pr_budget : Primrec budget := by
  have h : Primrec step := Primrec.nat_add.comp (pr_cost.comp pr_height) Primrec.id
  have r : Primrec realStep := h.comp h
  have c : Primrec cstep := r.comp r
  exact Primrec.nat_iterate (h := fun _ : ℕ => cstep)
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 16)
    (c.comp₂ Primrec₂.right)

lemma pr_size : Primrec₂ size := by
  have hs : Primrec swell := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id Primrec.id)
      (Primrec.nat_mul.comp Primrec.id Primrec.id)) (Primrec.const 1)
  exact Primrec.nat_iterate (h := fun _ : ℕ × ℕ => swell) Primrec.snd
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (hs.comp₂ Primrec₂.right)

lemma pr_total : Primrec (@total n) := by
  suffices h : ∀ s : Finset (Fin n), Primrec (fun v : V n => ∑ i ∈ s, ((v i).1+(v i).2)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Primrec.const (α := V n) (0:ℕ))
  | @insert i s hi ih =>
    have h : Primrec (fun v : V n => v i) := Primrec.fin_app.comp Primrec.id (Primrec.const i)
    simpa only [Finset.sum_insert hi] using Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.fst.comp h) (Primrec.snd.comp h)) ih

lemma pr_out : Primrec (@out n) := by
  have hd : Primrec den :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 4)
  have hl : Primrec lim :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id Primrec.id) (Primrec.const 1)
  have hp := Primrec₂.natPair.comp hl hl
  have hb : Primrec bound :=
    Primrec.nat_add.comp (Primrec₂.natPair.comp hp (Primrec₂.natPair.comp hp Primrec.id))
      (Primrec.const 1)
  exact hb.comp (hd.comp (pr_size.comp (pr_total.comp Primrec.fst)
    ((pr_height.comp pr_budget).comp Primrec.snd)))

end Grid296204
end

theorem OMA.solution : OMA.R_mo_296204_R1_H1_R1.H2 := by
  intro n _
  refine ⟨Grid296204.out,Grid296204.pr_out.to_comp,?_⟩
  intro v b U fits bad Q smp
  rintro ⟨k,hk,h⟩
  have hB : Grid296204.Bad v k := h
  obtain ⟨a,ha,hn⟩ := Grid296204.realize hk hB
  have hFits : ∀ q : Fin k → ℂ, fits k q ↔ Grid296204.Fits v q := fun q => Iff.rfl
  have hSmp : smp = Grid296204.sample := rfl
  refine ⟨k,a,hk,ha,?_⟩
  intro hfit
  apply hn
  have hg : Grid296204.Fits v (smp ∘ a) := (hFits (smp ∘ a)).mp hfit
  rwa [hSmp] at hg
