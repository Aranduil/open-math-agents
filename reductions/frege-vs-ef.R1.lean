import OMAStatements.S_frege_vs_ef
import Mathlib.Tactic

-- Reduction frege-vs-ef.R1 of Does Frege polynomially simulate Extended Frege?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open OMA.S_frege_vs_ef OMA.S_frege_vs_ef.Fml

namespace OMA.R_frege_vs_ef_R1

/-- Reorganize an EF proof within a polynomial budget c. Rank need only decrease
from a defined variable to its dependencies when both directions occur as lines
and the body lacks an ordinary Frege proof within the budget. The number of ranks
is logarithmic in c. Definitions may still share arbitrarily large subtrees. -/
def H1 : Prop :=
  ∃ A k : ℕ, ∀ φ : Fml, IsTautology φ →
    ∀ (D : List (ℕ × Fml)) (L : List Fml), IsEFProof D L φ →
      ∃ (E : List (ℕ × Fml)) (M : List Fml) (c d : ℕ) (r : ℕ → ℕ),
        IsEFProof E M φ ∧ efSize E M ≤ c ∧ 2^d ≤ c ∧
        c ≤ A * (efSize D L + 2)^k ∧ (∀ p, r p ≤ d) ∧
        ∀ p a, (p,a) ∈ E → imp (var p) a ∈ M → imp a (var p) ∈ M →
          ¬ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c) →
          ∀ q b, (q,b) ∈ E → Occurs q a → r q < r p

/-- Compress ordinary Frege proofs in a restricted range. The statement and line
count fit in m and the total symbol cost is at most quasipolynomial in m. The
new proof may change every line before the conclusion. -/
def H2 : Prop :=
  ∃ C k : ℕ, ∀ m d : ℕ, 2^d ≤ m → ∀ (φ : Fml) (Q : List Fml),
    IsFregeProof Q φ → size φ ≤ m → Q.length ≤ m → proofSize Q ≤ m^(d+2) →
      ∃ R, IsFregeProof R φ ∧ proofSize R ≤ C * (m+2)^k

lemma axMap (s : Fml → Fml) (sn : ∀ x, s (neg x) = neg (s x))
    (si : ∀ x y, s (imp x y) = imp (s x) (s y)) {a : Fml} (ha : IsAxiom a) :
    IsAxiom (s a) := by
  rcases ha with ⟨p,q,rfl⟩ | ⟨p,q,r,rfl⟩ | ⟨p,q,rfl⟩
  · exact Or.inl ⟨s p,s q,by simp only [si]⟩
  · exact Or.inr (Or.inl ⟨s p,s q,s r,by simp only [si]⟩)
  · exact Or.inr (Or.inr ⟨s p,s q,by simp only [si,sn]⟩)

/-- Express earlier-line references by membership in the strict prefix. -/
lemma derive_iff {H L : List Fml} :
    IsDerivation H L ↔ ∀ a b x, L = a ++ x :: b →
      IsAxiom x ∨ x ∈ H ∨ ∃ y, y ∈ a ∧ imp y x ∈ a := by
  constructor
  · intro h a b x e
    subst L
    specialize h a.length (by simp)
    simp only [List.get_eq_getElem, List.getElem_append_right (le_refl _),
      Nat.sub_self, List.getElem_cons_zero] at h
    rcases h with h | h | ⟨j,k,hj,hk,hji,hki,eq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [List.getElem_append_left hji, List.getElem_append_left hki] at eq
      exact Or.inr (Or.inr ⟨a[j], List.getElem_mem hji, eq ▸ List.getElem_mem hki⟩)
  · intro h i hi
    have split : L = L.take i ++ L[i] :: L.drop (i+1) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    rcases h _ _ _ split with h | h | ⟨y,hy,hxy⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨j,hj,ej⟩ := List.getElem_of_mem hy
      obtain ⟨k,hk,ek⟩ := List.getElem_of_mem hxy
      simp only [List.getElem_take] at ej ek
      rw [List.length_take] at hj hk
      refine Or.inr (Or.inr ⟨j,k,by omega,by omega,by omega,by omega,?_⟩)
      simp only [List.get_eq_getElem, ej, ek]

lemma canRepeat {H P : List Fml} (d : IsDerivation H P) {x : Fml} (hx : x ∈ P) :
    IsAxiom x ∨ x ∈ H ∨ ∃ y, y ∈ P ∧ imp y x ∈ P := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
  rcases derive_iff.mp d a b x rfl with h | h | ⟨y,h,hy⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨y,List.mem_append_left _ h,List.mem_append_left _ hy⟩)

lemma deriveAppend {H P L : List Fml} (d : IsDerivation H P)
    (f : ∀ a b x, L = a ++ x :: b →
      IsAxiom x ∨ x ∈ H ∨ ∃ y, y ∈ P ++ a ∧ imp y x ∈ P ++ a) :
    IsDerivation H (P ++ L) := by
  apply derive_iff.mpr
  intro a b x e
  rcases List.append_eq_append_iff.mp e with ⟨c,rfl,h⟩ | ⟨c,rfl,h⟩
  · exact f _ _ _ h
  · cases c with
    | nil => simp at h; subst L; simpa using f [] b x rfl
    | cons y cs =>
      simp only [List.cons_append,List.cons.injEq] at h
      exact derive_iff.mp d a cs x (by rw [h.1])

lemma concatDer {H P L : List Fml} (d : IsDerivation H P) (e : IsDerivation H L) :
    IsDerivation H (P ++ L) := by
  apply deriveAppend d
  intro a b x h
  rcases derive_iff.mp e a b x h with h | h | ⟨y,h,hy⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨y,List.mem_append_right _ h,List.mem_append_right _ hy⟩)

/-- Only the extra hypotheses actually appearing in L need certificates.
When a line is repeated, reuse its justification in the prefix. -/
lemma liftDer (s : Fml → Fml) (sn : ∀ x, s (neg x) = neg (s x))
    (si : ∀ x y, s (imp x y) = imp (s x) (s y)) {H G P L : List Fml}
    (d : IsDerivation G P) (e : IsDerivation H L)
    (sup : ∀ x ∈ H, x ∈ L → s x ∈ P) :
    IsDerivation G (P ++ L.map s) := by
  apply deriveAppend d
  intro a b x h
  obtain ⟨u,v,rfl,rfl,hv⟩ := List.map_eq_append_iff.mp h
  obtain ⟨z,w,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hv
  rcases derive_iff.mp e u w z rfl with hz | hz | ⟨y,hy,hyz⟩
  · exact .inl (axMap s sn si hz)
  · rcases canRepeat d (sup z hz (by simp)) with hn | hn | ⟨y,hy,hyz⟩
    · exact .inl hn
    · exact .inr (.inl hn)
    · exact .inr (.inr ⟨y,List.mem_append_left _ hy,List.mem_append_left _ hyz⟩)
  · refine .inr (.inr ⟨s y, List.mem_append_right _ (List.mem_map_of_mem hy), ?_⟩)
    rw [← si]
    exact List.mem_append_right _ (List.mem_map_of_mem hyz)

lemma mapLast {s : Fml → Fml} {L : List Fml} {φ : Fml} (P : List Fml)
    (h : ∃ h : L ≠ [], L.getLast h = φ) (fixed : s φ = φ) :
    ∃ h : P ++ L.map s ≠ [], (P ++ L.map s).getLast h = φ := by
  obtain ⟨hl,e⟩ := h
  have hm : L.map s ≠ [] := by simp [hl]
  refine ⟨by simp [hl],?_⟩
  rw [List.getLast_append_of_ne_nil _ hm,List.getLast_map,e,fixed]

lemma addLine {H P : List Fml} {x : Fml} (d : IsDerivation H P)
    (h : IsAxiom x ∨ x ∈ H ∨ ∃ y, y ∈ P ∧ imp y x ∈ P) :
    IsDerivation H (P ++ [x]) := by
  apply deriveAppend d
  intro a b z e
  have he := congrArg List.length e
  simp only [List.length_append,List.length_cons,List.length_nil] at he
  have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
  subst a
  simp only [List.nil_append,List.cons.injEq] at e
  simpa only [List.append_nil, ← e.1] using h

lemma emptyDer (H : List Fml) : IsDerivation H [] := by
  simp [IsDerivation]

lemma addAx {H P : List Fml} {x : Fml} (d : IsDerivation H P) (h : IsAxiom x) :
    IsDerivation H (P ++ [x]) := addLine d (.inl h)

lemma addMP {H P : List Fml} {x y : Fml} (d : IsDerivation H P)
    (h : y ∈ P) (k : imp y x ∈ P) : IsDerivation H (P ++ [x]) :=
  addLine d (.inr (.inr ⟨y,h,k⟩))

lemma costAppend (P L : List Fml) : proofSize (P ++ L) = proofSize P + proofSize L := by
  simp [proofSize]

lemma costOne (x : Fml) : proofSize [x] = size x := by simp [proofSize]

/-- The two images of a fully expanded definition coincide with this identity. -/
lemma identityBlock (x : Fml) :
    ∃ P, IsDerivation [] P ∧ imp x x ∈ P ∧ P.length = 5 ∧ proofSize P = 23 * size x + 18 := by
  let b := imp x x
  let c := imp x (imp b x)
  let d := imp x b
  let e := imp c (imp d b)
  have p₁ := addAx (x := c) (emptyDer []) (.inl ⟨x,b,rfl⟩)
  have p₂ := addAx (x := d) p₁ (.inl ⟨x,x,rfl⟩)
  have p₃ := addAx (x := e) p₂ (.inr (.inl ⟨x,b,x,rfl⟩))
  have p₄ := addMP (x := imp d b) (y := c) p₃ (by simp) (by simp [e])
  have p₅ := addMP (x := b) (y := d) p₄ (by simp) (by simp)
  refine ⟨_,p₅,by simp [b],rfl,?_⟩
  simp only [costAppend,costOne,e,d,c,b,size]
  have hz : proofSize [] = 0 := rfl
  omega

lemma costLines (s : Fml → Fml) {m : ℕ} (h : ∀ a, size (s a) ≤ size a * m) (L : List Fml) :
    proofSize (L.map s) ≤ proofSize L * m := by
  induction L with
  | nil => simp [proofSize]
  | cons a l ih =>
    have e := h a
    simp only [proofSize, List.map_cons,List.sum_cons,Nat.add_mul] at *
    exact Nat.add_le_add e ih

lemma newSub (s : Fml → Fml) (sn : ∀ x, s (neg x) = neg (s x))
    (si : ∀ x y, s (imp x y) = imp (s x) (s y)) (p : ℕ) (u : Fml) :
    ∃ t : Fml → Fml, (∀ x, t (neg x) = neg (t x)) ∧
      (∀ x y, t (imp x y) = imp (t x) (t y)) ∧ t (var p) = u ∧
      ∀ a, ¬ Occurs p a → t a = s a := by
  let t : Fml → Fml := Fml.rec (motive := fun _ => Fml)
    (fun i => if p = i then u else s (var i)) (fun _ a => neg a) (fun _ _ a b => imp a b)
  have tn : ∀ x, t (neg x) = neg (t x) := fun _ => rfl
  have ti : ∀ x y, t (imp x y) = imp (t x) (t y) := fun _ _ => rfl
  have tv : ∀ i, t (var i) = if p = i then u else s (var i) := fun _ => rfl
  refine ⟨t,tn,ti,by simp [tv],?_⟩
  intro a
  induction a with
  | var i => intro h; change p ≠ i at h; rw [tv, if_neg h]
  | neg a ih => intro h; rw [tn,sn,ih h]
  | imp a b ia ib =>
    intro h
    rw [ti,si,ia (fun ha => h (Or.inl ha)),ib (fun hb => h (Or.inr hb))]

/-- Construct a fixed formula B whose negation is provable. This makes
the cost of the negative replacement independent of the input proof. -/
lemma falseName :
    ∃ (B : Fml) (P : List Fml), IsDerivation [] P ∧ neg B ∈ P := by
  let T := imp (var 0) (imp (var 0) (var 0))
  let B := neg T
  let X := neg (neg B)
  let Th := fun x => ∃ P, IsDerivation [] P ∧ x ∈ P
  have ax : ∀ {x}, IsAxiom x → Th x := by
    intro x hx
    exact ⟨_,addAx (emptyDer []) hx,by simp⟩
  have mp : ∀ {a b}, Th a → Th (imp a b) → Th b := by
    intro a b ha hb
    obtain ⟨P,d,u⟩ := ha
    obtain ⟨Q,e,v⟩ := hb
    exact ⟨_,addMP (concatDer d e) (List.mem_append_left _ u)
      (List.mem_append_right _ v),by simp⟩
  have k : ∀ a b, Th (imp a (imp b a)) := fun a b => ax (.inl ⟨a,b,rfl⟩)
  have c : ∀ a b, Th (imp (imp (neg a) (neg b)) (imp b a)) :=
    fun a b => ax (.inr (.inr ⟨a,b,rfl⟩))
  have under : ∀ {a b d}, Th (imp a b) → Th (imp a (imp b d)) → Th (imp a d) := by
    intro a b d f g
    exact mp f (mp g (ax (.inr (.inl ⟨a,b,d,rfl⟩))))
  have chain : ∀ {a b d}, Th (imp a b) → Th (imp b d) → Th (imp a d) :=
    fun {a b d} f g => under f (mp g (k _ a))
  have t : Th T := k _ _
  have m : Th (imp X (imp (neg B) B)) := chain (k X (neg B)) (c B (neg B))
  have n : Th (imp X (imp T B)) := chain m (c B T)
  have r : Th (imp X B) := under (mp t (k T X)) n
  exact ⟨B,mp t (mp r (c (neg B) T))⟩

lemma toTrue (a : Fml) :
    ∃ P, IsDerivation [] P ∧ imp a (imp (var 0) (imp (var 0) (var 0))) ∈ P ∧
    P.length = 3 ∧ proofSize P ≤ 100 * (size a + 1) := by
  let t := imp (var 0) (imp (var 0) (var 0))
  have tcost : size t = 8 := by decide
  have d := addAx (x := t) (emptyDer []) (.inl ⟨var 0,var 0,rfl⟩)
  have e := addAx (x := imp t (imp a t)) d (.inl ⟨t,a,rfl⟩)
  have f := addMP (x := imp a t) (y := t) e (by simp) (by simp)
  refine ⟨_,f,by simp [t],rfl,?_⟩
  have hz : proofSize [] = 0 := rfl
  simp only [costAppend,costOne,size,tcost,hz]
  omega

lemma fromFalse {B : Fml} {P : List Fml} (d : IsDerivation [] P)
    (h : neg B ∈ P) (a : Fml) :
    ∃ Q, IsDerivation [] Q ∧ imp B a ∈ Q ∧ Q.length = P.length + 4 ∧
      proofSize Q ≤ proofSize P + 100 * (size a + size B + 1) := by
  have e := addAx (x := imp (neg B) (imp (neg a) (neg B))) d (.inl ⟨_,_,rfl⟩)
  have f := addMP (x := imp (neg a) (neg B)) (y := neg B) e
    (List.mem_append_left _ h) (by simp)
  have g := addAx (x := imp (imp (neg a) (neg B)) (imp B a)) f (.inr (.inr ⟨a,B,rfl⟩))
  have k := addMP (x := imp B a) (y := imp (neg a) (neg B)) g (by simp) (by simp)
  refine ⟨_,k,by simp,by simp,?_⟩
  simp only [costAppend,costOne,size]
  omega

/-- Process older definitions first. Replace a name by a fixed true formula
if only the implication into the name is needed, or if its body has a short Frege proof.
Use B for the opposite single direction. Expand only the remaining pairs.
Freshness lets each update preserve all earlier equations and the conclusion. -/
lemma oriented {φ : Fml} {D : List (ℕ × Fml)} (hd : ValidDefs φ D)
    (L : List Fml) (B : Fml) (c : ℕ) :
    ∃ s : Fml → Fml, (∀ x, s (neg x) = neg (s x)) ∧
      (∀ x y, s (imp x y) = imp (s x) (s y)) ∧ s φ = φ ∧
      (∀ i, (∀ z, (i,z) ∉ D) → s (var i) = var i) ∧
      ∀ p a, (p,a) ∈ D →
        (s (var p) = s a ∧ imp (var p) a ∈ L ∧ imp a (var p) ∈ L ∧
          ¬ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c)) ∨
        (s (var p) = imp (var 0) (imp (var 0) (var 0)) ∧
          (imp (var p) a ∉ L ∨ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c))) ∨
        (s (var p) = B ∧ imp a (var p) ∉ L) := by
  classical
  induction D with
  | nil => exact ⟨id,fun _ => rfl,fun _ _ => rfl,rfl,fun _ _ => rfl,by simp⟩
  | cons d ds ih =>
    rcases d with ⟨p,a⟩
    obtain ⟨hp,ha,hrest,hds⟩ := hd
    obtain ⟨s,sn,si,sφ,sv,se⟩ := ih hds
    let u := if imp (var p) a ∈ L ∧ ¬ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c) then
        if imp a (var p) ∈ L then s a else B
      else imp (var 0) (imp (var 0) (var 0))
    obtain ⟨t,tn,ti,tp,ts⟩ := newSub s sn si p u
    refine ⟨t,tn,ti,(ts φ hp).trans sφ,?_,?_⟩
    · intro i hi
      have hne : p ≠ i := by rintro rfl; exact hi a (by simp)
      rw [ts (var i) hne]
      exact sv i (fun z hz => hi z (by simp [hz]))
    · intro q b h
      rcases List.mem_cons.mp h with eq|hb
      · cases eq
        rw [tp,ts _ ha]
        by_cases f : imp (var p) a ∈ L ∧ ¬ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c)
        · by_cases g : imp a (var p) ∈ L
          · exact .inl ⟨by simp [u,f,g],f.1,g,f.2⟩
          · exact .inr (.inr ⟨by simp [u,f,g],g⟩)
        · exact .inr (.inl ⟨by unfold u; rw [if_neg f],by tauto⟩)
      · obtain ⟨hq,hab⟩ := hrest q b hb
        rw [ts (var q) hq, ts b hab]
        exact se q b hb

lemma localCost (s : Fml → Fml) (hn : ∀ a, s (neg a) = neg (s a))
    (hi : ∀ a b, s (imp a b) = imp (s a) (s b)) {m : ℕ} (hm : 1 ≤ m)
    (a : Fml) (hv : ∀ i, Occurs i a → size (s (var i)) ≤ size (var i) * m) :
    size (s a) ≤ size a * m := by
  induction a with
  | var i => exact hv i rfl
  | neg a ih =>
    specialize ih hv
    rw [hn,size,size,Nat.add_mul,one_mul]
    omega
  | imp a b ia ib =>
    specialize ia (fun i h => hv i (.inl h))
    specialize ib (fun i h => hv i (.inr h))
    rw [hi,size,size,Nat.add_mul,one_mul,Nat.add_mul]
    omega

lemma rhsCost {D : List (ℕ × Fml)} {p : ℕ} {a : Fml} (h : (p,a) ∈ D) (L : List Fml) :
    size a ≤ efSize D L := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  simp only [efSize,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

/-- Each actual expansion descends in rank. Paying at most n per level
bounds the size of a substituted variable by its original size times n^(d+1). -/
lemma rankCost {s : Fml → Fml} (sn : ∀ x, s (neg x) = neg (s x))
    (si : ∀ x y, s (imp x y) = imp (s x) (s y)) {B : Fml}
    {D : List (ℕ × Fml)} {L : List Fml} {r : ℕ → ℕ} {c : ℕ}
    (sv : ∀ i, (∀ z, (i,z) ∉ D) → s (var i) = var i)
    (hs : ∀ p a, (p,a) ∈ D →
        (s (var p) = s a ∧ imp (var p) a ∈ L ∧ imp a (var p) ∈ L ∧
          ¬ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c)) ∨
        (s (var p) = imp (var 0) (imp (var 0) (var 0)) ∧
          (imp (var p) a ∉ L ∨ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c))) ∨
        (s (var p) = B ∧ imp a (var p) ∉ L))
    (rank : ∀ p a, (p,a) ∈ D → imp (var p) a ∈ L → imp a (var p) ∈ L →
        ¬ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c) → ∀ q b, (q,b) ∈ D → Occurs q a → r q < r p)
    {n d : ℕ} (hn : 512 ≤ n) (hb : size B ≤ n) (he : efSize D L ≤ n)
    (hr : ∀ p, r p ≤ d) :
    ∀ i, size (s (var i)) ≤ size (var i) * n^(d+1) := by
  have hn' : 0 < n := by omega
  have nn : ∀ k, n ≤ n^(k+1) := by
    intro k
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hn')
  have f : ∀ k i, r i = k → size (s (var i)) ≤ size (var i) * n^(k+1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i e
      have sm : n ≤ size (var i) * n^(k+1) :=
        (nn k).trans (Nat.le_mul_of_pos_left _ (by rw [size]; omega))
      by_cases hi : ∃ a, (i,a) ∈ D
      · obtain ⟨a,ha⟩ := hi
        rcases hs i a ha with ⟨ea,u,v,z⟩|⟨ea,_⟩|⟨ea,_⟩
        · rw [ea]
          have hv : ∀ j, Occurs j a → size (s (var j)) ≤ size (var j) * n^k := by
            intro j hj
            by_cases jh : ∃ b, (j,b) ∈ D
            · obtain ⟨b,h⟩ := jh
              have hjk : r j < k := (rank i a ha u v z j b h hj).trans_eq e
              exact (ih (r j) hjk j rfl).trans
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn' hjk))
            · rw [sv j (fun z hz => jh ⟨z,hz⟩)]
              exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hn')
          have bound : size a ≤ n := (rhsCost ha L).trans he
          apply (localCost s sn si (Nat.pow_pos hn') a hv).trans
          calc
            size a * n^k ≤ n * n^k := Nat.mul_le_mul_right _ bound
            _ = n^(k+1) := (pow_succ' n k).symm
            _ ≤ size (var i) * n^(k+1) := Nat.le_mul_of_pos_left _ (by rw [size]; omega)
        · rw [ea]
          exact (show size (imp (var 0) (imp (var 0) (var 0))) ≤ 512 by decide).trans
            (hn.trans sm)
        · rw [ea]; exact hb.trans sm
      · rw [sv i (fun z hz => hi ⟨z,hz⟩)]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hn')
  intro i
  exact (f (r i) i rfl).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hn' (Nat.succ_le_succ (hr i))))

lemma sizeFacts {D : List (ℕ × Fml)} {L : List Fml} {φ : Fml} (e : IsEFProof D L φ) :
    D.length ≤ efSize D L ∧ L.length ≤ efSize D L ∧
      size φ ≤ efSize D L ∧ proofSize L ≤ efSize D L := by
  have hd : D.length ≤ (D.map fun d => size (var d.1) + size d.2 + 1).sum := by
    clear e
    induction D with
    | nil => simp
    | cons d ds ih => rw [List.length_cons,List.map_cons,List.sum_cons]; omega
  have hl : L.length ≤ proofSize L := by
    clear e
    induction L with
    | nil => simp
    | cons a l ih =>
      have ha : 0 < size a := by cases a <;> rw [size] <;> omega
      simp only [proofSize,List.length_cons,List.map_cons,List.sum_cons] at *
      omega
  have hc : size φ ≤ proofSize L := by
    obtain ⟨h,hφ⟩ := e.2.2
    have hmem : φ ∈ L := hφ ▸ List.getLast_mem h
    obtain ⟨u,v,rfl⟩ := List.append_of_mem hmem
    simp only [proofSize,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  unfold efSize
  unfold proofSize at *
  omega

/-- Substitute throughout an ordinary proof of the defining body, then
derive both directions between that body and a fixed instance of the first axiom. -/
lemma shortBlock {s : Fml → Fml} (sn : ∀ x, s (neg x) = neg (s x))
    (si : ∀ x y, s (imp x y) = imp (s x) (s y)) {c w : ℕ}
    (short : ∀ J, proofSize J ≤ c → proofSize (J.map s) ≤ w)
    {a : Fml} (ha : size (s a) ≤ w) (hw : 512 ≤ w)
    (cert : ∃ J, IsFregeProof J a ∧ proofSize J ≤ c) :
    ∃ R, IsDerivation [] R ∧ imp (imp (var 0) (imp (var 0) (var 0))) (s a) ∈ R ∧
      imp (s a) (imp (var 0) (imp (var 0) (var 0))) ∈ R ∧
      R.length ≤ c + 5 ∧ proofSize R ≤ 512 * w := by
  obtain ⟨J,⟨dj,nj,ej⟩,cj⟩ := cert
  have lj : J.length ≤ c := by
    have h : IsEFProof [] J a := ⟨trivial,dj,nj,ej⟩
    have l := (sizeFacts h).2.1
    simpa [efSize] using l.trans (show efSize [] J ≤ c by simpa [efSize] using cj)
  let t := imp (var 0) (imp (var 0) (var 0))
  have ct : size t = 8 := by decide
  have dm : IsDerivation [] (J.map s) :=
    liftDer s sn si (emptyDer []) dj (by simp)
  have am : s a ∈ J.map s := List.mem_map_of_mem (ej ▸ List.getLast_mem nj)
  have de := addAx (x := imp (s a) (imp t (s a))) dm (.inl ⟨s a,t,rfl⟩)
  have df := addMP (x := imp t (s a)) (y := s a) de (List.mem_append_left _ am) (by simp)
  obtain ⟨Q,dq,hq,lq,cq⟩ := toTrue (s a)
  refine ⟨_,concatDer df dq, List.mem_append_left _ (by simp [t]),
    List.mem_append_right _ hq,?_,?_⟩
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  · have cm := short J cj
    simp only [costAppend,costOne,size,ct]
    omega

lemma gateBlock {s : Fml → Fml} (sn : ∀ x, s (neg x) = neg (s x))
    (si : ∀ x y, s (imp x y) = imp (s x) (s y))
    {B : Fml} {P : List Fml} (dp : IsDerivation [] P) (np : neg B ∈ P)
    {L : List Fml} {c : ℕ} {p : ℕ} {a : Fml}
    (casesP : (s (var p) = s a ∧ imp (var p) a ∈ L ∧ imp a (var p) ∈ L ∧
          ¬ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c)) ∨
        (s (var p) = imp (var 0) (imp (var 0) (var 0)) ∧
          (imp (var p) a ∉ L ∨ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c))) ∨
        (s (var p) = B ∧ imp a (var p) ∉ L))
    {n w : ℕ} (hn : 512 ≤ n) (hw : n ≤ w) (hb : size B ≤ n) (hc : proofSize P ≤ n)
    (hl : P.length + 4 ≤ n) (ha : size (s a) ≤ w)
    (bound : c + 5 ≤ n) (short : ∀ J, proofSize J ≤ c → proofSize (J.map s) ≤ w) :
    ∃ Q, IsDerivation [] Q ∧ (imp (var p) a ∈ L → s (imp (var p) a) ∈ Q) ∧
      (imp a (var p) ∈ L → s (imp a (var p)) ∈ Q) ∧
      Q.length ≤ n ∧ proofSize Q ≤ n * w := by
  have le := Nat.mul_le_mul_right w hn
  rw [si,si]
  rcases casesP with ⟨e,_,_⟩|⟨e,f⟩|⟨e,f⟩
  · obtain ⟨Q,d,h,l,c⟩ := identityBlock (s a)
    rw [e]
    exact ⟨Q,d,fun _ => h,fun _ => h,by omega,by omega⟩
  · rw [e]
    rcases f with f|f
    · obtain ⟨Q,d,h,l,g⟩ := toTrue (s a)
      exact ⟨Q,d,fun h' => (f h').elim,fun _ => h,by omega,by omega⟩
    · obtain ⟨Q,d,h,g,l,q⟩ := shortBlock sn si short ha (hn.trans hw) f
      exact ⟨Q,d,fun _ => h,fun _ => g,l.trans bound,q.trans le⟩
  · obtain ⟨Q,d,h,l,c⟩ := fromFalse dp np (s a)
    rw [e]
    exact ⟨Q,d,fun _ => h,fun h' => (f h').elim,by omega,by omega⟩

lemma prefixBlocks {s : Fml → Fml} {L : List Fml} {D : List (ℕ × Fml)} {n w : ℕ}
    (blocks : ∀ p a, (p,a) ∈ D →
      ∃ Q, IsDerivation [] Q ∧ (imp (var p) a ∈ L → s (imp (var p) a) ∈ Q) ∧
        (imp a (var p) ∈ L → s (imp a (var p)) ∈ Q) ∧
        Q.length ≤ n ∧ proofSize Q ≤ n * w) :
    ∃ R, IsDerivation [] R ∧ (∀ x ∈ extAxioms D, x ∈ L → s x ∈ R) ∧
      R.length ≤ D.length * n ∧ proofSize R ≤ D.length * (n * w) := by
  induction D with
  | nil => exact ⟨[],emptyDer [],by simp [extAxioms],by simp,by simp [proofSize]⟩
  | cons d ds ih =>
    rcases d with ⟨p,a⟩
    obtain ⟨R,dr,hr,lr,cr⟩ := ih (fun q b h => blocks q b (List.mem_cons_of_mem _ h))
    obtain ⟨Q,dq,hq,eq,lq,cq⟩ := blocks p a (by simp)
    refine ⟨Q ++ R,concatDer dq dr,?_,?_,?_⟩
    · intro x h hx
      change x ∈ imp (var p) a :: imp a (var p) :: extAxioms ds at h
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_append_left _ (hq hx)
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_append_left _ (eq hx)
      exact List.mem_append_right _ (hr x h hx)
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    · rw [costAppend,List.length_cons,Nat.succ_mul]; omega

lemma totals {n d : ℕ} (hn : 512 ≤ n) :
    n * n + n ≤ n ^ 3 ∧
    n * (n * (n * n^(d+1))) + n * n^(d+1) ≤ (n ^ 3)^(d+2) := by
  have hn' : 0 < n := by omega
  have upper : n*n + 1 ≤ n^3 := by
    have h := Nat.mul_le_mul_right (n*n) (show 2 ≤ n by omega)
    have e := Nat.mul_le_mul hn hn
    rw [show n^3 = n * (n*n) by ring]
    omega
  constructor
  · have h := Nat.mul_le_mul_right (n*n) (show 2 ≤ n by omega)
    have e := Nat.le_mul_of_pos_left n hn'
    rw [show n^3 = n * (n*n) by ring]
    omega
  · calc
      _ = (n*n + 1) * n^(d+2) := by rw [pow_succ' n (d+1)]; ring
      _ ≤ n^3 * n^(d+2) := Nat.mul_le_mul_right _ upper
      _ ≤ _ := by
        rw [← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right hn' (by omega)

/-- Unconditional elimination at any given rank. For fixed d this gives
a polynomial even with arbitrarily many definitions. At logarithmic rank the
line count remains polynomial and the symbol count becomes quasipolynomial. -/
lemma translate {φ : Fml} {D : List (ℕ × Fml)} {L : List Fml} (e : IsEFProof D L φ)
    {B : Fml} {P : List Fml} (dp : IsDerivation [] P) (np : neg B ∈ P)
    {n d : ℕ} (hn : 512 ≤ n) (hb : size B ≤ n) (hc : proofSize P ≤ n)
    (hl : P.length + 4 ≤ n) (he : efSize D L ≤ n)
    {c : ℕ} (bound : c + 5 ≤ n) {r : ℕ → ℕ} (hr : ∀ p, r p ≤ d)
    (rank : ∀ p a, (p,a) ∈ D → imp (var p) a ∈ L → imp a (var p) ∈ L →
        ¬ (∃ J, IsFregeProof J a ∧ proofSize J ≤ c) → ∀ q b, (q,b) ∈ D → Occurs q a → r q < r p) :
    ∃ Q, IsFregeProof Q φ ∧ size φ ≤ n^3 ∧ Q.length ≤ n^3 ∧
      proofSize Q ≤ (n^3)^(d+2) := by
  obtain ⟨s,sn,si,sf,sv,hs⟩ := oriented e.1 L B c
  have hn' : 0 < n := by omega
  have hv := rankCost sn si sv hs rank hn hb he hr
  have hsiz := fun a => localCost s sn si (Nat.pow_pos hn') a (fun i _ => hv i)
  let w := n * n^(d+1)
  have hw : n ≤ w := Nat.le_mul_of_pos_right _ (Nat.pow_pos hn')
  have blocks := fun p a (ha : (p,a) ∈ D) =>
    gateBlock sn si dp np (hs p a ha) hn hw hb hc hl
      ((hsiz a).trans (Nat.mul_le_mul_right _ ((rhsCost ha L).trans he))) bound
      (fun J h => (costLines s hsiz J).trans (Nat.mul_le_mul_right _ (h.trans (by omega))))
  obtain ⟨R,dr,hx,lr,cr⟩ := prefixBlocks blocks
  obtain ⟨ld,ll,cf,cl⟩ := sizeFacts e
  have dl := ld.trans he
  have ml := ll.trans he
  have hu := cl.trans he
  have u := totals (d := d) hn
  refine ⟨R ++ L.map s,⟨liftDer s sn si dr e.2.1 hx,mapLast R e.2.2 sf⟩,?_,?_,?_⟩
  · have bound := u.1
    omega
  · rw [List.length_append,List.length_map]
    exact (Nat.add_le_add (lr.trans (Nat.mul_le_mul_right n dl)) ml).trans u.1
  · rw [costAppend]
    exact (Nat.add_le_add (cr.trans (Nat.mul_le_mul_right _ dl))
      ((costLines s hsiz L).trans (Nat.mul_le_mul_right _ hu))).trans u.2

lemma composeBounds {z c a k t : ℕ} (hz : 1 ≤ z) (h : c ≤ a * z^k) :
    (c+t)^3 + 2 ≤ ((a+t)^3+2) * z^(k*3) := by
  have hf : c+t ≤ (a+t) * z^k := by
    rw [Nat.add_mul]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_right _ (Nat.pow_pos hz))
  rw [Nat.add_mul,pow_mul,← mul_pow]
  exact Nat.add_le_add (Nat.pow_le_pow_left hf _)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos hz)))

theorem main : H1 → H2 → type_of% @OMA.S_frege_vs_ef.main := by
  rintro ⟨A,k,normalize⟩ ⟨C,j,compress⟩
  obtain ⟨B,P,dp,np⟩ := falseName
  let t := 512 + size B + proofSize P + P.length
  refine ⟨C * ((A+t)^3+2)^j, k*3*j, ?_⟩
  intro φ hφ D L e
  obtain ⟨E,M,c,d,r,f,he,hd,hc,hr,rank⟩ := normalize φ hφ D L e
  let n := c+t
  obtain ⟨Q,hq,sφ,lq,wq⟩ := translate f dp np (n := n)
    (by unfold n t; omega) (by unfold n t; omega) (by unfold n t; omega)
    (by unfold n t; omega) (by unfold n t; omega) (c := c) (by unfold n t; omega) hr rank
  have hdn : 2^d ≤ n^3 := by
    have hn : n ≤ n^3 := Nat.le_self_pow (by decide) _
    exact hd.trans ((Nat.le_add_right _ t).trans hn)
  obtain ⟨R,hR,wR⟩ := compress (n^3) d hdn φ Q hq sφ lq wq
  refine ⟨R,hR,wR.trans ?_⟩
  rw [Nat.mul_assoc C, pow_mul _ (k*3) j, ← mul_pow]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (composeBounds (by omega) hc) j)

end OMA.R_frege_vs_ef_R1
