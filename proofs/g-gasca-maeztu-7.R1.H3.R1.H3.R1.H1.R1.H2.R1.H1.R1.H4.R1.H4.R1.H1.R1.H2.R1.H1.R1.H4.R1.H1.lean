import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1

/-!
# Support bound in the isolated balanced triple

Original problem by @thatoneguy006. This proves the isolated class hypothesis H1
of the balanced reduction PR 419431. The orbit coverage through triples
adapts the kernel-checked certificates from sibling PR 418103.
The new reindexing preserves the number of distinct edges and an all-row
color. The incidence check uses three missing colors and one common color.
Among thirty-five representatives, twenty-five already have small support.
The rest are excluded by exact linear parametrizations and incidence tests.
-/
namespace ThreeTail.Orb
open Function
abbrev Row := (Fin 5 → Fin 5) × (Fin 5 → Fin 5)
abbrev Block := List Row
def Realizes (X Y : Fin 5 → ℚ) (g : Block) : Prop :=
  ∀ a ∈ g, ∀ i, X i + Y (a.1 i) = X (a.2 i) + Y (a.2 i)
end ThreeTail.Orb

namespace ThreeTail.Orb
open Function Finset
abbrev I := Fin 5
abbrev H := Fin 3
abbrev Perm := Equiv.Perm I
def slots : List I := [0,1,2,3,4]
lemma slots_mem (i : I) : i ∈ slots := by
  fin_cases i <;> simp [slots]

def anchor : Row := (id,id)

def atSlot (p : I → I) (a : I) : I :=
  if p 0 = a then 0 else if p 1 = a then 1 else if p 2 = a then 2 else
  if p 3 = a then 3 else 4

lemma slot_right (p : I → I) (hp : Surjective p) (a : I) : p (atSlot p a) = a := by
  obtain ⟨i,rfl⟩ := hp a
  unfold atSlot
  split_ifs <;> first | assumption | (fin_cases i <;> simp_all)

def fitsPair (r q : Row) : Bool :=
  slots.all (fun i =>
    ((r.1 i == q.1 i) == (r.2 i == q.2 i)) &&
    let k := atSlot r.1 (q.1 i)
    ((k == i) == (r.2 k == q.2 i))) &&
    slots.any (fun i => r.1 i != q.1 i)

lemma slot_bool (a b c d : I) : ((a == b) == (c == d)) = true ↔ (a=b ↔ c=d) := by
  rw [beq_iff_eq,Bool.eq_iff_iff]
  simp

lemma fitsPair_of (x y : I → ℚ) (hx : Injective x) (hy : Injective y)
    (hu : Injective fun i => x i + y i) (r q : Row) (hr : Surjective r.1)
    (er : ∀ i, x i + y (r.1 i) = x (r.2 i) + y (r.2 i))
    (eq : ∀ i, x i + y (q.1 i) = x (q.2 i) + y (q.2 i))
    (hn : r.1 ≠ q.1) : fitsPair r q = true := by
  rw [fitsPair,Bool.and_eq_true_iff,List.all_eq_true,List.any_eq_true]
  constructor
  · intro i _
    rw [Bool.and_eq_true_iff]
    constructor <;> rw [slot_bool]
    · constructor
      · intro e
        apply hu
        change x (r.2 i) + y (r.2 i) = x (q.2 i) + y (q.2 i)
        rw [← er, ← eq,e]
      · intro e
        have he := (er i).trans ((by rw [e] : x (r.2 i) + y (r.2 i) = x (q.2 i) + y (q.2 i)).trans (eq i).symm)
        exact hy (add_left_cancel he)
    · let k := atSlot r.1 (q.1 i)
      have hk : r.1 k = q.1 i := slot_right _ hr _
      constructor
      · intro e
        apply hu
        change x (r.2 k) + y (r.2 k) = x (q.2 i) + y (q.2 i)
        rw [← er, ← eq,hk,show k=i from e]
      · intro e
        apply hx
        have he := er k
        rw [hk, show r.2 k = q.2 i from e, ← eq] at he
        exact add_right_cancel he
  · by_contra! h
    exact hn (funext fun i => by simpa using h i (slots_mem i))

def maps5 : List (I → I) := slots.permutations.map fun a i => a.getD i.val 0

lemma maps5_mem (p : Perm) : (⇑p) ∈ maps5 := by
  apply List.mem_map.mpr
  refine ⟨List.ofFn p, List.mem_permutations.mpr ?_, ?_⟩
  · have h := p.ofFn_comp_perm (id : I → I)
    rw [List.ofFn_id] at h
    exact h
  · funext i
    fin_cases i <;> rfl

def allRows : List Row := maps5.flatMap fun p => maps5.map fun s => (p,s)
def source : List Row := allRows.filter (fitsPair anchor)

lemma source_intro (p s : Perm) (ok : fitsPair anchor (p,s) = true) :
    ((⇑p,⇑s) : Row) ∈ source := by
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,maps5_mem p,List.mem_map.mpr ⟨_,maps5_mem s,rfl⟩⟩,ok⟩
end ThreeTail.Orb

namespace ThreeTail.Orb
abbrev LinCert := Nat × Fin 5 × Fin 5 × Int × List (Nat × Fin 5 × Int)

def deltaL (i k : Fin 5) : ℤ := if k = i then 1 else 0

def combL (g : Block) (b : Bool) (k : Fin 5) :
    List (Nat × Fin 5 × Int) → ℤ
  | [] => 0
  | (r,s,z)::l =>
    match g[r]? with
    | none => 0
    | some a => z * (deltaL (if b then a.1 s else s) k - deltaL (a.2 s) k) +
        combL g b k l

def goalL (c : LinCert) (b : Bool) (k : Fin 5) : ℤ :=
  if c.1 == 2 || c.1 == b.toNat then
    c.2.2.2.1 * (deltaL c.2.1 k - deltaL c.2.2.1 k)
  else 0

def blocked (g : Block) (c : LinCert) : Bool :=
  decide (c.1 < 3) && decide (c.2.1 ≠ c.2.2.1) && decide (0 < c.2.2.2.1) &&
  c.2.2.2.2.all (fun t => decide (t.1 < g.length)) &&
  (List.finRange 5).all (fun k =>
    combL g false k c.2.2.2.2 == goalL c false k &&
    combL g true k c.2.2.2.2 == goalL c true k)

def evalL (v : Fin 5 → ℚ) (f : Fin 5 → ℤ) : ℚ :=
  ∑ k, (f k : ℚ) * v k

lemma stepL (v : Fin 5 → ℚ) (i j : Fin 5) (z : ℤ) (f : Fin 5 → ℤ) :
    evalL v (fun k => z * (deltaL i k - deltaL j k) + f k) =
    z * (v i - v j) + evalL v f := by
  simp [evalL, deltaL, add_mul, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, ite_mul]

lemma pureL (v : Fin 5 → ℚ) (i j : Fin 5) (z : ℤ) :
    evalL v (fun k => z * (deltaL i k - deltaL j k)) =
    z * (v i - v j) := by
  simpa [evalL] using stepL v i j z (fun _ => 0)

lemma zeroL {g : Block} {x y : Fin 5 → ℚ} (he : Realizes x y g)
    (l : List (Nat × Fin 5 × Int)) :
    evalL x (fun k => combL g false k l) + evalL y (fun k => combL g true k l) = 0 := by
  induction l with
  | nil => simp [combL,evalL]
  | cons t l ih =>
    rcases t with ⟨r,s,z⟩
    cases ha : g[r]? with
    | none => simp [combL, ha, evalL]
    | some a =>
      have heq := he a (List.mem_of_getElem? ha) s
      simp only [combL,ha,Bool.false_eq_true,if_false,if_true,stepL]
      linear_combination (z : ℚ) * heq + ih

theorem blocked_sound {g : Block} {c : LinCert} (ht : blocked g c = true)
    (x y : Fin 5 → ℚ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hu : Function.Injective fun i => x i + y i) (he : Realizes x y g) : False := by
  obtain ⟨t,i,j,z,l⟩ := c
  simp only [blocked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨ht,hij⟩,hz⟩,_⟩, hc⟩ := ht
  have H := zeroL he l
  have eqx : (fun k => combL g false k l) = (fun k => goalL (t,i,j,z,l) false k) :=
    funext fun k => (hc k (by simp)).1
  have eqy : (fun k => combL g true k l) = (fun k => goalL (t,i,j,z,l) true k) :=
    funext fun k => (hc k (by simp)).2
  rw [eqx,eqy] at H
  have hn : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht' with rfl|rfl|rfl
  · simp [goalL, pureL, show evalL y (fun _ => 0) = 0 by simp [evalL]] at H
    exact hij (hx (sub_eq_zero.mp (H.resolve_left hz.ne')))
  · simp [goalL, pureL, show evalL x (fun _ => 0) = 0 by simp [evalL]] at H
    exact hij (hy (sub_eq_zero.mp (H.resolve_left hz.ne')))
  · simp only [goalL,beq_self_eq_true,Bool.true_or,if_true,pureL] at H
    rw [← mul_add] at H
    apply hij
    apply hu
    dsimp
    have := (mul_eq_zero.mp H).resolve_left hn
    linear_combination this

end ThreeTail.Orb

namespace ThreeTail.Cert
open Function Finset
abbrev Pattern := (Fin 3 → Fin 5 → Fin 5) × (Fin 3 → Fin 5 → Fin 5)
def edges (p : Fin 3 → Fin 5 → Fin 5) :=
  univ.image fun a : Fin 3 × Fin 5 => (a.2,p a.1 a.2)

lemma sizeMono (p q : Fin 3 → Fin 5 → Fin 5) (D R : Equiv.Perm (Fin 5))
    (h : ∀ j, ∃ k, ∀ i, R (q k i) = p j (D i)) : (edges p).card ≤ (edges q).card := by
  let e := fun t : Fin 5 × Fin 5 => (D.symm t.1,R.symm t.2)
  have he : Injective e := by
    intro a b heq
    exact Prod.ext (D.symm.injective (congrArg Prod.fst heq)) (R.symm.injective (congrArg Prod.snd heq))
  rw [← card_image_of_injective _ he]
  apply card_le_card
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp ha
  obtain ⟨k,hk⟩ := h j
  exact mem_image.mpr ⟨(k,D.symm i),mem_univ _,Prod.ext rfl
    (R.injective (by simp [e,hk]))⟩

def Exact (g : Pattern) : Prop :=
  ∃ X Y Z W : Fin 5 → ℚ, Injective X ∧ Injective Y ∧ Injective Z ∧
    (Injective fun i => X i - Z i) ∧
    (Injective fun i => X i + Y i) ∧
    (∀ h i, X i + Y (g.1 h i) = X (g.2 h i) + Y (g.2 h i)) ∧
    (∀ h i, Z i + W (g.1 h i) = Z (g.2 h i) + W (g.2 h i)) ∧
    (∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (g.1 h i) = k) ↔ h ≠ j) ∧
    (∃ k, ∀ h, ∃ i, Z i + Y (g.1 h i) = k) ∧ 13 < (edges g.1).card
end ThreeTail.Cert

namespace ThreeTail.Orb
open Function Finset

structure Scene where
  x : I → ℚ
  y : I → ℚ
  z : I → ℚ
  w : I → ℚ
  p : H → Perm
  s : H → Perm
  hx : Injective x
  hy : Injective y
  hz : Injective z
  hd : Injective fun i => x i - z i
  high : 13 < (Cert.edges (fun h => p h)).card
  com : ∃ k, ∀ h, ∃ i, z i + y (p h i) = k
  hu : Injective fun i => x i + y i
  hp : Injective fun h => ⇑(p h)
  ex : ∀ h i, x i + y (p h i) = x (s h i) + y (s h i)
  ez : ∀ h i, z i + w (p h i) = z (s h i) + w (s h i)
  inc : ∀ j, ∃ k, ∀ h, (∃ i, z i + y (p h i) = k) ↔ h ≠ j

def Scene.row (a : Scene) (h : H) : Row := (a.p h, a.s h)
def Covers (a : Scene) (g : Block) := ∀ r ∈ g, ∃ h, a.row h = r
def Fits (g : Block) := ∃ a : Scene, Covers a g

lemma Covers.real {a : Scene} {g : Block} (hg : Covers a g) : Realizes a.x a.y g := by
  intro r hr
  obtain ⟨h,rfl⟩ := hg r hr
  exact a.ex h

lemma fresh {a : Scene} {g : Block} (hn : g.length < 3) :
    ∃ h, a.row h ∉ g := by
  classical
  by_contra! h
  have inj : Injective a.row := fun i j e => a.hp (congrArg Prod.fst e)
  have sub : univ.image a.row ⊆ g.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact List.mem_toFinset.mpr (h i)
  have he := (card_le_card sub).trans (List.toFinset_card_le g)
  rw [card_image_of_injective univ inj,card_univ] at he
  exact hn.not_ge he

lemma is_fit {a : Scene} {g : Block} (g0 : anchor ∈ g) (hg : Covers a g) (hn : g.length < 3) :
    ∃ h, fitsPair anchor (a.row h) = true ∧
      (∀ b ∈ g, fitsPair b (a.row h) = true) ∧ Covers a (g ++ [a.row h]) := by
  obtain ⟨h,hh⟩ := fresh (a:=a) hn
  have Hf : ∀ b ∈ g, fitsPair b (a.row h) = true := by
    intro b hb
    obtain ⟨k,rfl⟩ := hg b hb
    apply fitsPair_of a.x a.y a.hx a.hy a.hu _ _ (a.p k).surjective (a.ex k) (a.ex h)
    exact fun e => hh ((a.hp e) ▸ hb)
  refine ⟨h,Hf _ g0,Hf,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h0|h0
  · exact hg r h0
  · exact ⟨h, (List.mem_singleton.mp h0).symm⟩

def transport (g u : Block) (d : I → I) (b : Row) : Prop :=
  b ∈ g ∧ Bijective d ∧ ∀ r ∈ u, ∃ t ∈ g,
    (∀ i, t.1 (d i) = b.1 (d (r.1 i))) ∧
    (∀ i, t.2 (d i) = b.2 (d (r.2 i)))

lemma move {g u : Block} {d : I → I} {b : Row} (ht : transport g u d b)
    (hf : Fits g) : Fits u := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨hb,hd,he⟩ := ht
  obtain ⟨j,rfl⟩ := ha b hb
  let D : Perm := Equiv.ofBijective d hd
  let R := D.trans (a.p j)
  let S := D.trans (a.s j)
  let np (h : H) := (D.trans (a.p h)).trans R.symm
  let ns (h : H) := (D.trans (a.s h)).trans S.symm
  have rp (h i) : R (np h i) = a.p h (D i) := R.apply_symm_apply _
  have sp (h i) : S (ns h i) = a.s h (D i) := S.apply_symm_apply _
  have ps (h k) (he : (⇑(np h)) = ⇑(np k)) : h = k := by
    apply a.hp
    funext i
    obtain ⟨i,rfl⟩ := D.surjective i
    change a.p h (D i) = a.p k (D i)
    rw [← rp, ← rp, congrFun he i]
  have hu : Injective (fun i => a.x (D i) + a.y (R i)) := by
    intro i k hi
    change a.x (D i) + a.y (a.p j (D i)) = a.x (D k) + a.y (a.p j (D k)) at hi
    rw [a.ex,a.ex] at hi
    exact D.injective ((a.s j).injective (a.hu hi))
  refine ⟨⟨a.x ∘ D,a.y ∘ R,a.z ∘ D,a.w ∘ R,np,ns,
    a.hx.comp D.injective,a.hy.comp R.injective,a.hz.comp D.injective,a.hd.comp D.injective,?_,?_,hu,ps,?_,?_,?_⟩,?_⟩
  · exact a.high.trans_le (Cert.sizeMono _ _ D R (fun h => ⟨h,rp h⟩))
  · obtain ⟨k,hk⟩ := a.com
    refine ⟨k, fun h => ?_⟩
    obtain ⟨i,hi⟩ := hk h
    obtain ⟨i,rfl⟩ := D.surjective i
    exact ⟨i,by simp only [comp_apply,rp,hi]⟩
  · intro h i
    simp only [comp_apply,rp]
    exact (a.ex h (D i)).trans ((congrArg (fun k => a.x k + a.y k) (sp h i).symm).trans
      (a.ex j (D (ns h i))).symm)
  · intro h i
    simp only [comp_apply,rp]
    exact (a.ez h (D i)).trans ((congrArg (fun k => a.z k + a.w k) (sp h i).symm).trans
      (a.ez j (D (ns h i))).symm)
  · intro k
    obtain ⟨c,hc⟩ := a.inc k
    refine ⟨c,fun h => ?_⟩
    simp only [comp_apply,rp]
    rw [← hc h]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨D i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨i,rfl⟩ := D.surjective i
      exact ⟨i,hi⟩
  · intro r hr
    obtain ⟨t,ht,hp,hs⟩ := he r hr
    obtain ⟨k,rfl⟩ := ha t ht
    refine ⟨k,Prod.ext ?_ ?_⟩
    · funext i
      exact R.injective ((rp k i).trans (hp i))
    · funext i
      exact S.injective ((sp k i).trans (hs i))

def finalBlock (g : Cert.Pattern) : Block := List.ofFn (fun h => (g.1 h,g.2 h))
lemma terminal {g : Cert.Pattern} (hin : Injective fun h => ((g.1 h,g.2 h) : Row))
    (hf : Fits (finalBlock g)) : Cert.Exact g := by
  obtain ⟨a,ha⟩ := hf
  choose f hf using fun h => ha (g.1 h,g.2 h) (List.mem_ofFn.mpr ⟨h,rfl⟩)
  have inj : Injective f := by
    intro i j hij
    apply hin
    change (g.1 i,g.2 i) = (g.1 j,g.2 j)
    rw [← hf, ← hf, hij]
  refine ⟨a.x,a.y,a.z,a.w,a.hx,a.hy,a.hz,a.hd,a.hu,?_,?_,?_,?_,?_⟩
  · intro h
    have e : (⇑(a.p (f h))) = g.1 h := congrArg Prod.fst (hf h)
    have e' : (⇑(a.s (f h))) = g.2 h := congrArg Prod.snd (hf h)
    rw [← e, ← e']
    exact a.ex _
  · intro h
    have e : (⇑(a.p (f h))) = g.1 h := congrArg Prod.fst (hf h)
    have e' : (⇑(a.s (f h))) = g.2 h := congrArg Prod.snd (hf h)
    rw [← e, ← e']
    exact a.ez _
  · intro j
    obtain ⟨c,hc⟩ := a.inc (f j)
    refine ⟨c,fun h => ?_⟩
    have e : (⇑(a.p (f h))) = g.1 h := congrArg Prod.fst (hf h)
    rw [← e,hc,inj.ne_iff]
  · obtain ⟨c,hc⟩ := a.com
    refine ⟨c,fun h => ?_⟩
    have e : (⇑(a.p (f h))) = g.1 h := congrArg Prod.fst (hf h)
    rw [← e]
    exact hc _
  · refine a.high.trans_le (Cert.sizeMono _ _ (Equiv.refl _) (Equiv.refl _) ?_)
    intro j
    obtain ⟨k,rfl⟩ := (inj.bijective_of_finite).2 j
    have eh : (⇑(a.p (f k))) = g.1 k := congrArg Prod.fst (hf k)
    exact ⟨k,fun i => (congrFun eh i).symm⟩
end ThreeTail.Orb
namespace ThreeTail.Orb
open Function

abbrev Witness := Sum LinCert (Nat × Nat × (I → I))

def matched (b : Row) (d : I → I) (r t : Row) : Bool :=
  slots.all fun i =>
    t.1 (d i) == b.1 (d (r.1 i)) && t.2 (d i) == b.2 (d (r.2 i))

def changes (g u : Block) (d : I → I) (j : Nat) : Bool :=
  match g[j]? with
  | none => false
  | some b =>
    slots.all (fun i => d (atSlot d i) == i) &&
    u.all (fun r => g.any (matched b d r))

lemma changes_sound {g u : Block} {d : I → I} {j : Nat}
    (ht : changes g u d j = true) (hf : Fits g) : Fits u := by
  unfold changes at ht
  split at ht
  · contradiction
  next b hb =>
    obtain ⟨hd,hr⟩ := Bool.and_eq_true_iff.mp ht
    apply move (b := b) (d := d) _ hf
    have sur : Surjective d := fun i => ⟨_,beq_iff_eq.mp (List.all_eq_true.mp hd i (slots_mem i))⟩
    refine ⟨List.mem_of_getElem? hb,⟨Finite.injective_iff_surjective.mpr sur,sur⟩,?_⟩
    intro r h
    obtain ⟨t,hg,hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr r h)
    have hm' (i : I) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hm i (slots_mem i))
    exact ⟨t,hg,fun i => beq_iff_eq.mp (hm' i).1,fun i => beq_iff_eq.mp (hm' i).2⟩

def tests (g : Block) (out : List Block) : Witness → Bool
  | .inl c => blocked g c
  | .inr (i,j,d) =>
    match out[i]? with
    | some u => changes g u d j
    | none => false

lemma tests_sound {g : Block} {out : List Block} {w : Witness} (ht : tests g out w = true)
    (hf : Fits g) : ∃ u ∈ out, Fits u := by
  rcases w with c | ⟨i,j,d⟩
  · obtain ⟨a,ha⟩ := hf
    exact (blocked_sound ht a.x a.y a.hx a.hy a.hu ha.real).elim
  · simp only [tests] at ht
    split at ht
    next u hu => exact ⟨u,List.mem_of_getElem? hu, changes_sound ht hf⟩
    contradiction

def extensions (g : Block) (pool : Block) : Block :=
  pool.filter (fun a => g.tail.all (fun b => fitsPair b a))

def sweep (g : Block) (out : List Block) : Block → List Witness → Bool
  | [],_ => true
  | _::_,[] => false
  | a::l,w::ws => tests (g ++ [a]) out w && sweep g out l ws

lemma sweep_sound {g : Block} {out : List Block} {cs : Block} {ws : List Witness}
    (ht : sweep g out cs ws = true) (a : Row) (ha : a ∈ cs)
    (hf : Fits (g ++ [a])) : ∃ u ∈ out, Fits u := by
  induction cs generalizing ws with
  | nil => contradiction
  | cons r l ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [sweep,Bool.and_eq_true_iff] at ht
      rcases List.mem_cons.mp ha with rfl|hh
      · exact tests_sound ht.1 hf
      · exact ih ht.2 hh

def advance (g : Block) (out : List Block) :=
  Fits g → ∃ u ∈ out, Fits u

lemma step {g : Block} {pool : Block} {out : List Block} {ws : List Witness}
    (hp : ∀ p s : Perm, fitsPair anchor (p,s) = true → ((⇑p,⇑s) : Row) ∈ pool)
    (g0 : anchor ∈ g) (hn : g.length < 3)
    (ht : sweep g out (extensions g pool) ws = true) : advance g out := by
  rintro ⟨a,ha⟩
  obtain ⟨h,hb,hf,hc⟩ := is_fit g0 ha hn
  apply sweep_sound ht (a.row h) _ ⟨a,hc⟩
  exact List.mem_filter.mpr ⟨hp _ _ hb,List.all_eq_true.mpr fun b he => hf b (List.mem_of_mem_tail he)⟩

lemma glue {g : Block} {us vs : List Block}
    (a : advance g us) (b : ∀ u ∈ us, advance u vs) : advance g vs := by
  intro f
  obtain ⟨u,hu,hf⟩ := a f
  exact b u hu hf
end ThreeTail.Orb

namespace ThreeTail.Orb
open Function Finset
def distinctRows (g : Cert.Pattern) : Bool :=
  ([0,1,2] : List H).all fun h =>
    ([0,1,2] : List H).all fun k =>
      h == k || slots.any (fun i => g.1 h i != g.1 k i)

lemma distinct_sound {g : Cert.Pattern} (hs : distinctRows g = true) :
    Injective fun h => ((g.1 h,g.2 h) : Row) := by
  have mem (h : H) : h ∈ ([0,1,2] : List H) := by fin_cases h <;> simp
  intro h k eq
  have pe := congrArg Prod.fst eq
  change g.1 h = g.1 k at pe
  have hb := List.all_eq_true.mp (List.all_eq_true.mp hs h (mem h)) k (mem k)
  simpa [pe] using hb


lemma launch (x y z w : I → ℚ) (p : H → Perm) (c : H → ℚ) (d : ℚ)
    (hx : Injective x) (hy : Injective y) (hz : Injective z)
    (hd : Injective fun i => x i - z i)
    (hu : ∀ h, Injective fun i => x i + y (p h i))
    (sym : ∀ h i, ∃ j, (x i + y (p h i),z i + w (p h i)) =
      (x j + y (p 0 j),z j + w (p 0 j)))
    (lab : ∀ h k, (∃ i, z i + y (p h i) = c k) ↔ k ≠ h)
    (com : ∀ h, ∃ i, z i + y (p h i) = d)
    (hi : 13 < (Cert.edges fun h => p h).card) : Fits [anchor] := by
  choose s hs using sym
  have hs0 (i) : s 0 i = i := hu 0 (congrArg Prod.fst (hs 0 i).symm)
  have hsi (h) : Injective (s h) := by
    intro i j e
    exact hu h (congrArg Prod.fst ((hs h i).trans (e ▸ (hs h j).symm)))
  let t := fun h => Equiv.ofBijective (s h) (hsi h).bijective_of_finite
  let r := fun h => (p h).trans (p 0).symm
  have hr (h i) : p 0 (r h i) = p h i := (p 0).apply_symm_apply _
  have hri : Injective (fun h => ⇑(r h)) := by
    intro g h eq
    by_contra ne
    obtain ⟨i,hi⟩ := (lab g h).mpr (Ne.symm ne)
    apply (lab h h).mp _ rfl
    have he : p g i = p h i := (hr g i).symm.trans ((congrArg (p 0) (congrFun eq i)).trans (hr h i))
    exact ⟨i,by rw [← he]; exact hi⟩
  refine ⟨⟨x,y ∘ p 0,z,w ∘ p 0,r,t,hx,hy.comp (p 0).injective,hz,hd,?_,?_,hu 0,hri,?_,?_,?_⟩,?_⟩
  · exact hi.trans_le (Cert.sizeMono _ _ (Equiv.refl _) (p 0) (fun h => ⟨h,hr h⟩))
  · exact ⟨d,fun h => by simp only [comp_apply,hr];exact com h⟩
  · intro h i
    rw [comp_apply,hr]
    exact congrArg Prod.fst (hs h i)
  · intro h i
    rw [comp_apply,hr]
    exact congrArg Prod.snd (hs h i)
  · intro j
    refine ⟨c j,fun h => ?_⟩
    simp only [comp_apply,hr,lab,ne_comm]
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact ⟨0,Prod.ext (funext fun i => (p 0).symm_apply_apply _) (funext hs0)⟩
end ThreeTail.Orb

namespace ThreeTail.Cert
def p00 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![0,2,1,4,3]]
def s00 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![0,4,3,2,1]]
def p01 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,0,4,2,3]]
def s01 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,3,0,4,1]]
def p02 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,0,4,2,3]]
def s02 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,3,1,4,0]]
def p03 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,3,4]]
def s03 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,1,3,4]]
def p04 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,4,3]]
def s04 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![3,4,1,2,0]]
def p05 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,0,4,3]]
def s05 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![4,0,3,2,1]]
def p06 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,4,0,3]]
def s06 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,0,3,4,1]]
def p07 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![1,2,4,0,3]]
def s07 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![2,4,3,1,0]]
def p08 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![2,3,0,1,4]]
def s08 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![1,2,3,0,4]]
def p09 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![2,3,4,0,1]]
def s09 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![1,0,3,4,2]]
def p10 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![2,3,4,0,1]]
def s10 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![1,2,3,4,0]]
def p11 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![2,3,4,0,1]]
def s11 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![4,2,3,1,0]]
def p12 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![2,3,4,1,0]]
def s12 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![1,0,3,4,2]]
def p13 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,3,4,2],![2,3,4,1,0]]
def s13 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,1,4,2,3],![4,2,3,0,1]]
def p14 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,3,2,4]]
def s14 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![3,2,1,0,4]]
def p15 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,3,4,2,0]]
def s15 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![2,0,3,4,1]]
def p16 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,3,2,4]]
def s16 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![3,2,0,1,4]]
def p17 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,4,2,3]]
def s17 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,4,3,0,1]]
def p18 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,4,2,3]]
def s18 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![3,2,0,4,1]]
def p19 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,0,4,3,2]]
def s19 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,4,1,3,0]]
def p20 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,2,3,0,4]]
def s20 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,3,0,1,4]]
def p21 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,3,4,0,2]]
def s21 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,4,3,1,0]]
def p22 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,3,4,2,0]]
def s22 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,0,1,4,3]]
def p23 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,1,4,3],![1,3,4,2,0]]
def s23 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,2,1],![2,4,0,1,3]]
def p24 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,0,4,2,3]]
def s24 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![3,2,0,4,1]]
def p25 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,2,4,0,3]]
def s25 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![4,3,0,2,1]]
def p26 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,3,0,4,2]]
def s26 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![4,2,3,1,0]]
def p27 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,3,4,0,2]]
def s27 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![3,2,0,4,1]]
def p28 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,3,4,0,2]]
def s28 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![4,0,3,2,1]]
def p29 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,4,0,3,2]]
def s29 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,3,4,1,2],![4,2,1,3,0]]
def p30 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,0,4,2,3]]
def s30 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,4,1,2,3],![4,3,0,1,2]]
def p31 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,2,4,0,3]]
def s31 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,4,1,2,3],![2,4,3,1,0]]
def p32 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,3,4,0,2]]
def s32 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,4,1,2,3],![2,0,3,4,1]]
def p33 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,3,4,0,2]]
def s33 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,4,1,2,3],![4,2,3,1,0]]
def p34 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,2,3,4,1],![1,4,0,3,2]]
def s34 : Fin 3 → Fin 5 → Fin 5 := ![![0,1,2,3,4],![0,4,1,2,3],![2,0,4,3,1]]
def table : Fin 35 → Pattern := ![(p00,s00),(p01,s01),(p02,s02),(p03,s03),(p04,s04),(p05,s05),(p06,s06),(p07,s07),(p08,s08),(p09,s09),(p10,s10),(p11,s11),(p12,s12),(p13,s13),(p14,s14),(p15,s15),(p16,s16),(p17,s17),(p18,s18),(p19,s19),(p20,s20),(p21,s21),(p22,s22),(p23,s23),(p24,s24),(p25,s25),(p26,s26),(p27,s27),(p28,s28),(p29,s29),(p30,s30),(p31,s31),(p32,s32),(p33,s33),(p34,s34)]
end ThreeTail.Cert

/-! Kernel-only four-coefficient terminal eliminator. -/
namespace ThreeTail.Cert
open Function

structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

def ev (A B C D : ℚ) (v : V) : ℚ := v.a*A+v.b*B+v.c*C+v.d*D

def sub (x y : V) : V := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def cmb (a b : ℤ) (x y : V) : V :=
  ⟨a*x.a-b*y.a,a*x.b-b*y.b,a*x.c-b*y.c,a*x.d-b*y.d⟩
def cut (r x : V) : V :=
  if r.a != 0 then cmb r.a x.a x r else
  if r.b != 0 then cmb r.b x.b x r else
  if r.c != 0 then cmb r.c x.c x r else
  if r.d != 0 then cmb r.d x.d x r else x

def zero (x : V) : Bool := x.a == 0 && x.b == 0 && x.c == 0 && x.d == 0

lemma ev_sub (A B C D : ℚ) (x y : V) :
    ev A B C D (sub x y) = ev A B C D x - ev A B C D y := by
  simp [sub,ev]
  ring

lemma ev_cmb (A B C D : ℚ) (a b : ℤ) (x y : V) :
    ev A B C D (cmb a b x y) = a*ev A B C D x-b*ev A B C D y := by
  simp [cmb,ev]
  ring

lemma cut_sound (A B C D : ℚ) (r : V) (h : ev A B C D r = 0) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ x, ev A B C D (cut r x) = k * ev A B C D x := by
  by_cases ha : r.a = 0
  · by_cases hb : r.b = 0
    · by_cases hc : r.c = 0
      · by_cases hd : r.d = 0
        · exact ⟨1, one_ne_zero, fun x => by simp [cut,ha,hb,hc,hd]⟩
        · exact ⟨r.d, by exact_mod_cast hd, fun x => by simp [cut,ha,hb,hc,hd,ev_cmb,h]⟩
      · exact ⟨r.c, by exact_mod_cast hc, fun x => by simp [cut,ha,hb,hc,ev_cmb,h]⟩
    · exact ⟨r.b, by exact_mod_cast hb, fun x => by simp [cut,ha,hb,ev_cmb,h]⟩
  · exact ⟨r.a, by exact_mod_cast ha, fun x => by simp [cut,ha,ev_cmb,h]⟩

def reduce (x y z : V) (u : V) : V :=
  let r := sub x y
  cut (cut r (sub x z)) (cut r u)

lemma reduce_sound (A B C D : ℚ) (x y z : V)
    (h : ev A B C D x = ev A B C D y)
    (h' : ev A B C D x = ev A B C D z) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ u, ev A B C D (reduce x y z u) = k * ev A B C D u := by
  obtain ⟨a,ha,ea⟩ := cut_sound A B C D (sub x y) (by rw [ev_sub,h,sub_self])
  obtain ⟨b,hb,eb⟩ := cut_sound A B C D (cut (sub x y) (sub x z))
    (by rw [ea,ev_sub,h',sub_self,mul_zero])
  exact ⟨b*a,mul_ne_zero hb ha, fun u => by rw [reduce,eb,ea,mul_assoc]⟩

abbrev Rows := Fin 4 → List V

def rotate (h : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  if h = 0 then (1,2,3) else if h = 1 then (0,2,3) else if h = 2 then (0,1,3) else (0,1,2)

def avoid (A B C D : ℚ) (xs : List V) : Prop :=
  ∀ x ∈ xs, ev A B C D x ≠ 0

def incident (A B C D : ℚ) (r : Rows) (h : Fin 4) : Prop :=
  ∃ k : ℚ, ∀ i, (∃ x ∈ r i, ev A B C D x = k) ↔ i ≠ h ∧ i ≠ 3

/- Each obligation chooses one occurrence in each of three rows.
   The three values coincide; the omitted row must avoid their common value. -/
structure Choice where
  x : V
  y : V
  z : V
  other : List V

def Choice.sol (t : V → ℚ) (q : Choice) : Prop :=
  t q.x = t q.y ∧ t q.x = t q.z ∧ ∀ a ∈ q.other, t q.x ≠ t a

def Choice.next (q : Choice) (bad : List V) : List V :=
  (q.other.map (sub q.x) ++ bad).map (reduce q.x q.y q.z)

def Choice.push (q : Choice) (f : V → V) : Choice :=
  ⟨f q.x,f q.y,f q.z,q.other.map f⟩

def choices (r : Rows) (bad : List V) (j : Fin 4) : List Choice :=
  let h := rotate j
  (r h.1).flatMap fun x =>
  (r h.2.1).flatMap fun y =>
  (if h.2.2 = 3 then [y] else r h.2.2).filterMap fun z =>
    let q : Choice := ⟨x,y,z,r j⟩
    if (q.next bad).any zero then none else some q

lemma avoid_nonzero {A B C D : ℚ} {bad : List V} (ha : avoid A B C D bad) :
    bad.any zero = false := by
  apply Bool.eq_false_iff.mpr
  intro hn
  obtain ⟨v,hv,hzv⟩ := List.any_eq_true.mp hn
  simp [zero] at hzv
  exact ha v hv (by simp [ev,hzv.1.1.1,hzv.1.1.2,hzv.1.2,hzv.2])

lemma next_sound {A B C D : ℚ} {q : Choice} {bad : List V}
    (ha : avoid A B C D bad) (hq : q.sol (ev A B C D)) :
    avoid A B C D (q.next bad) := by
  obtain ⟨a,ane,e⟩ := reduce_sound A B C D q.x q.y q.z hq.1 hq.2.1
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  rw [e]
  apply mul_ne_zero ane
  rcases List.mem_append.mp hw with hw|hw
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    rw [ev_sub]
    exact sub_ne_zero.mpr (hq.2.2 u hu)
  exact ha w hw

lemma choose_sound {A B C D : ℚ} {bad : List V} {r : Rows} {j : Fin 4}
    (ha : avoid A B C D bad) (hc : incident A B C D r j) :
    ∃ q ∈ choices r bad j, q.sol (ev A B C D) := by
  obtain ⟨k,hk⟩ := hc
  let h := rotate j
  have hh := (show ∀ i : Fin 4, (rotate i).1 ≠ i ∧ (rotate i).1 ≠ 3 ∧
      (rotate i).2.1 ≠ i ∧ (rotate i).2.1 ≠ 3 ∧ (rotate i).2.2 ≠ i from by decide) j
  obtain ⟨x,hx,ex⟩ := (hk _).mpr ⟨hh.1,hh.2.1⟩
  obtain ⟨y,hy,ey⟩ := (hk _).mpr ⟨hh.2.2.1,hh.2.2.2.1⟩
  obtain ⟨z,hz,ez⟩ : ∃ z ∈ (if h.2.2 = 3 then [y] else r h.2.2), ev A B C D z = k := by
    split
    · exact ⟨y,List.mem_singleton_self _,ey⟩
    next ht => exact (hk _).mpr ⟨hh.2.2.2.2,ht⟩
  let q : Choice := ⟨x,y,z,r j⟩
  have hq : q.sol (ev A B C D) := by
    refine ⟨ex.trans ey.symm, ex.trans ez.symm, ?_⟩
    intro v hv eq
    exact ((hk _).mp ⟨v,hv,eq.symm.trans ex⟩).1 rfl
  refine ⟨q,?_,hq⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_filterMap.mpr ⟨z,hz,?_⟩⟩⟩
  change (if (q.next bad).any zero then none else some q) = some q
  simp [avoid_nonzero (next_sound ha hq)]

def walk (bad : List V) : ℕ → List (List Choice) → Bool
  | 0,_ => true
  | _+1,[] => true
  | n+1,M :: ms => M.any fun q =>
      let b := q.next bad
      !(b.any zero) && walk b n (ms.map fun s => s.map (fun t => t.push (reduce q.x q.y q.z)))

lemma walk_sound {A B C D : ℚ} {bad : List V} (ms : List (List Choice)) (n : ℕ)
    (ha : avoid A B C D bad)
    (hc : ∀ M ∈ ms, ∃ q ∈ M, q.sol (ev A B C D)) :
    walk bad n ms = true := by
  induction n generalizing bad ms with
  | zero => rfl
  | succ n ih =>
    cases ms with
    | nil => rfl
    | cons M ms =>
      obtain ⟨q,hq,hs⟩ := hc M (List.mem_cons_self ..)
      rw [walk]
      apply List.any_eq_true.mpr
      refine ⟨q,hq,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · simp [avoid_nonzero (next_sound ha hs)]
      · apply ih _ (next_sound ha hs)
        intro N hn
        obtain ⟨B',hb,rfl⟩ := List.mem_map.mp hn
        obtain ⟨a,ha',ht⟩ := hc B' (List.mem_cons_of_mem _ hb)
        obtain ⟨r,hr,er⟩ := reduce_sound A B C D q.x q.y q.z hs.1 hs.2.1
        refine ⟨_,List.mem_map.mpr ⟨a,ha',rfl⟩,?_⟩
        refine ⟨by simp only [Choice.push,er,ht.1],by simp only [Choice.push,er,ht.2.1],?_⟩
        intro v hv
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
        rw [Choice.push, er, er]
        exact fun eq => ht.2.2 u hu (mul_left_cancel₀ hr eq)

def search (r : Rows) (bad : List V) (hs : List (Fin 4)) : Bool :=
  walk bad hs.length (hs.map (choices r bad))

lemma search_sound (A B C D : ℚ) (r : Rows) (bad : List V) (hs : List (Fin 4))
    (ha : avoid A B C D bad) (hc : ∀ i ∈ hs, incident A B C D r i) :
    search r bad hs = true := by
  apply walk_sound _ _ ha
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact choose_sound ha (hc i hi)

def sumV (x y : V) : V := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
lemma ev_sum (A B C D : ℚ) (x y : V) :
    ev A B C D (sumV x y) = ev A B C D x + ev A B C D y := by
  simp [sumV,ev]
  ring

def cells (f : Fin 5 → V) : List V := [f 0,f 1,f 2,f 3,f 4]

lemma mem_cells (v : V) (f : Fin 5 → V) : v ∈ cells f ↔ ∃ i, f i = v := by
  simp [cells]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp

def bans (f : Fin 5 → V) : List V :=
  [sub (f 0) (f 1),sub (f 0) (f 2),sub (f 0) (f 3),sub (f 0) (f 4),
   sub (f 1) (f 2),sub (f 1) (f 3),sub (f 1) (f 4),
   sub (f 2) (f 3),sub (f 2) (f 4),sub (f 3) (f 4)]

lemma bans_sound {A B C D : ℚ} {f : Fin 5 → V} {v : Fin 5 → ℚ} (h : Injective v)
    (e : ∀ i, ev A B C D (f i) = v i - v 0) : avoid A B C D (bans f) := by
  have diff (i j : Fin 5) (ne : i ≠ j) : ev A B C D (sub (f i) (f j)) ≠ 0 := by
    rw [ev_sub,e,e]
    exact sub_ne_zero.mpr (fun h0 => ne (h (sub_left_inj.mp h0)))
  intro r hr
  simp only [bans,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact diff _ _ (by decide)

def check (p : Fin 3 → Fin 5 → Fin 5) (x y z : Fin 5 → V) (order : List (Fin 4)) : Bool :=
  search (fun h : Fin 4 => if s : h.val < 3 then cells (fun i => sumV (z i) (y (p ⟨h.val,s⟩ i))) else [])
    (bans (fun i => sub (x i) (z i)) ++ bans z ++ bans y ++ bans x ++ bans (fun i => sumV (x i) (y i))) order

theorem reject (p : Fin 3 → Fin 5 → Fin 5) (x y z : Fin 5 → V) (order : List (Fin 4))
    (test : check p x y z order = false)
    (X Y Z : Fin 5 → ℚ) (hX : Injective X) (hY : Injective Y) (hZ : Injective Z)
    (hU : Injective (fun i => X i + Y i)) (hD : Injective (fun i => X i - Z i))
    (labels : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p h i) = k) ↔ h ≠ j)
    (common : ∃ k, ∀ h, ∃ i, Z i + Y (p h i) = k)
    (A B C D : ℚ)
    (ex : ∀ i, ev A B C D (x i) = X i - X 0)
    (ey : ∀ i, ev A B C D (y i) = Y i - Y 0)
    (ez : ∀ i, ev A B C D (z i) = Z i - Z 0) : False := by
  let R : Rows := fun h => if s : h.val < 3 then cells (fun i => sumV (z i) (y (p ⟨h.val,s⟩ i))) else []
  let b := bans (fun i => sub (x i) (z i)) ++ bans z ++ bans y ++ bans x ++ bans (fun i => sumV (x i) (y i))
  have bu := bans_sound (f := fun i => sumV (x i) (y i)) (A := A) (B := B)
    (C := C) (D := D) hU (fun i => by rw [ev_sum,ex,ey]; ring)
  have hb : avoid A B C D b := by
    intro v hv
    simp only [b,List.mem_append] at hv
    rcases hv with (((h|h)|h)|h)|h
    · exact bans_sound (f := fun i => sub (x i) (z i)) (A := A) (B := B) (C := C) (D := D) hD (fun i => by rw [ev_sub,ex,ez]; ring) v h
    · exact bans_sound hZ ez v h
    · exact bans_sound hY ey v h
    · exact bans_sound hX ex v h
    · exact bu v h
  have hcol : ∀ i ∈ order, incident A B C D R i := by
    intro j _
    obtain ⟨k,hk⟩ : ∃ k, ∀ h : Fin 3, (∃ i, Z i + Y (p h i) = k) ↔ h.val ≠ j.val := by
      by_cases hj : j.val < 3
      · obtain ⟨l,hl⟩ := labels ⟨j.val,hj⟩
        exact ⟨l,fun h => (hl h).trans (not_congr Fin.ext_iff)⟩
      · obtain ⟨l,hl⟩ := common
        exact ⟨l, fun h => iff_of_true (hl h) (by omega)⟩
    refine ⟨k - (Z 0 + Y 0),?_⟩
    intro h
    by_cases hh : h.val < 3
    · have hne : h ≠ 3 := by omega
      simp only [R,dif_pos hh,mem_cells, and_iff_left hne]
      have same : h.val ≠ j.val ↔ h ≠ j :=
        ⟨fun h0 he => h0 (congrArg Fin.val he),fun h0 he => h0 (Fin.ext he)⟩
      refine Iff.trans ?_ ((hk ⟨h.val,hh⟩).trans same)
      constructor
      · rintro ⟨_,⟨i,rfl⟩,he⟩
        rw [ev_sum,ez,ey] at he
        exact ⟨i,by exact sub_left_inj.mp (show Z i + Y (p ⟨h.val,hh⟩ i) - (Z 0 + Y 0) = k - (Z 0 + Y 0) by rw [← he]; ring)⟩
      · rintro ⟨i,he⟩
        exact ⟨_,⟨i,rfl⟩,by rw [ev_sum,ez,ey,← he]; ring⟩
    · have h3 : h = 3 := by omega
      simp [R,h3]
  exact Bool.false_ne_true (test.symm.trans (search_sound _ _ _ _ R b order hb hcol))
end ThreeTail.Cert

namespace ThreeTail.Orb
open Function
def rowMaps : List (I → I) := slots.permutations'.map fun a i => a.getD i.val 0
lemma rowMaps_mem (p : Perm) : (⇑p) ∈ rowMaps := by
  apply List.mem_map.mpr
  refine ⟨List.ofFn p, List.mem_permutations'.mpr ?_, ?_⟩
  · have h := p.ofFn_comp_perm (id : I → I)
    rw [List.ofFn_id] at h
    exact h
  · funext i
    fin_cases i <;> rfl

def candidates : List Row := rowMaps.flatMap fun p =>
  (rowMaps.filter (fun s => fitsPair anchor (p,s))).map fun s => (p,s)

lemma candidates_mem (p s : Perm) (ok : fitsPair anchor (p,s) = true) :
    ((⇑p,⇑s) : Row) ∈ candidates := by
  exact List.mem_flatMap.mpr ⟨_,rowMaps_mem p,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨rowMaps_mem s,ok⟩,rfl⟩⟩


def eqSlot (f g : I → I) := slots.all (fun i => f i == g i)

def matchPool : Block → Block → Bool
  | [], [] => true
  | a::l,b::r => eqSlot a.1 b.1 && eqSlot a.2 b.2 && matchPool l r
  | _,_ => false

lemma matchPool_sound (l r : Block) (h : matchPool l r = true) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [matchPool]
  | cons a l ih =>
    cases r with
    | nil => simp [matchPool] at h
    | cons b r =>
      simp only [matchPool, Bool.and_eq_true,eqSlot,List.all_eq_true,beq_iff_eq] at h
      have he : a = b := Prod.ext (funext fun i => h.1.1 i (slots_mem i))
        (funext fun i => h.1.2 i (slots_mem i))
      rw [he,ih r h.2]


set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def pool : Block := [
  (![1,2,0,3,4],![2,0,1,3,4]),
  (![1,2,3,0,4],![2,3,0,1,4]),
  (![1,2,3,0,4],![3,0,1,2,4]),
  (![1,2,3,4,0],![2,3,4,0,1]),
  (![1,2,3,4,0],![3,0,4,1,2]),
  (![1,2,3,4,0],![3,4,0,1,2]),
  (![1,2,3,4,0],![3,4,1,0,2]),
  (![1,2,3,4,0],![3,0,4,2,1]),
  (![1,2,3,4,0],![3,4,0,2,1]),
  (![1,2,3,4,0],![2,0,4,1,3]),
  (![1,2,3,4,0],![2,4,0,1,3]),
  (![1,2,3,4,0],![2,4,1,0,3]),
  (![1,2,3,4,0],![4,0,1,2,3]),
  (![1,2,3,4,0],![4,3,0,1,2]),
  (![1,2,3,4,0],![4,3,1,0,2]),
  (![1,2,3,4,0],![4,3,0,2,1]),
  (![2,0,1,3,4],![1,2,0,3,4]),
  (![2,1,3,0,4],![3,1,0,2,4]),
  (![2,1,3,4,0],![3,1,4,0,2]),
  (![2,1,3,4,0],![4,1,0,2,3]),
  (![0,2,3,1,4],![0,3,1,2,4]),
  (![2,0,3,1,4],![1,3,0,2,4]),
  (![2,0,3,1,4],![3,2,1,0,4]),
  (![2,3,0,1,4],![1,2,3,0,4]),
  (![2,3,0,1,4],![1,0,3,2,4]),
  (![2,3,0,1,4],![3,0,1,2,4]),
  (![2,3,0,1,4],![3,2,1,0,4]),
  (![2,3,1,0,4],![1,0,3,2,4]),
  (![2,3,1,0,4],![3,2,0,1,4]),
  (![2,3,1,4,0],![3,2,4,0,1]),
  (![2,3,1,4,0],![3,0,4,1,2]),
  (![2,3,1,4,0],![3,4,0,1,2]),
  (![2,3,1,4,0],![3,0,4,2,1]),
  (![2,3,1,4,0],![3,4,0,2,1]),
  (![2,3,1,4,0],![1,2,4,0,3]),
  (![2,3,1,4,0],![1,0,4,2,3]),
  (![2,3,1,4,0],![1,4,0,2,3]),
  (![2,3,1,4,0],![4,2,0,1,3]),
  (![2,3,1,4,0],![4,2,3,0,1]),
  (![2,3,1,4,0],![1,4,3,0,2]),
  (![2,3,1,4,0],![4,0,3,1,2]),
  (![2,3,1,4,0],![4,0,3,2,1]),
  (![0,2,3,4,1],![0,3,4,1,2]),
  (![0,2,3,4,1],![0,4,1,2,3]),
  (![2,0,3,4,1],![3,2,4,1,0]),
  (![2,0,3,4,1],![1,3,4,0,2]),
  (![2,0,3,4,1],![1,3,4,2,0]),
  (![2,0,3,4,1],![3,4,0,1,2]),
  (![2,0,3,4,1],![3,4,1,0,2]),
  (![2,0,3,4,1],![3,4,1,2,0]),
  (![2,0,3,4,1],![1,2,4,0,3]),
  (![2,0,3,4,1],![1,4,0,2,3]),
  (![2,0,3,4,1],![4,2,0,1,3]),
  (![2,0,3,4,1],![4,2,1,0,3]),
  (![2,0,3,4,1],![4,3,0,1,2]),
  (![2,0,3,4,1],![4,3,1,0,2]),
  (![2,0,3,4,1],![4,3,1,2,0]),
  (![2,3,0,4,1],![3,2,4,1,0]),
  (![2,3,0,4,1],![3,0,4,1,2]),
  (![2,3,0,4,1],![3,4,1,0,2]),
  (![2,3,0,4,1],![3,4,1,2,0]),
  (![2,3,0,4,1],![1,2,4,0,3]),
  (![2,3,0,4,1],![1,0,4,2,3]),
  (![2,3,0,4,1],![4,0,1,2,3]),
  (![2,3,0,4,1],![4,2,1,0,3]),
  (![2,3,0,4,1],![4,2,3,1,0]),
  (![2,3,0,4,1],![1,4,3,0,2]),
  (![2,3,0,4,1],![1,4,3,2,0]),
  (![2,3,0,4,1],![4,0,3,1,2]),
  (![2,3,4,0,1],![1,2,3,4,0]),
  (![2,3,4,0,1],![3,2,1,4,0]),
  (![2,3,4,0,1],![1,0,3,4,2]),
  (![2,3,4,0,1],![3,0,1,4,2]),
  (![2,3,4,0,1],![3,4,0,1,2]),
  (![2,3,4,0,1],![3,4,1,2,0]),
  (![2,3,4,0,1],![1,2,0,4,3]),
  (![2,3,4,0,1],![1,4,0,2,3]),
  (![2,3,4,0,1],![4,0,1,2,3]),
  (![2,3,4,0,1],![4,2,0,1,3]),
  (![2,3,4,0,1],![4,2,3,1,0]),
  (![2,3,4,0,1],![1,4,3,2,0]),
  (![2,3,4,0,1],![4,0,3,1,2]),
  (![2,3,4,1,0],![3,2,0,4,1]),
  (![2,3,4,1,0],![1,0,3,4,2]),
  (![2,3,4,1,0],![3,0,1,4,2]),
  (![2,3,4,1,0],![3,4,1,0,2]),
  (![2,3,4,1,0],![3,4,0,2,1]),
  (![2,3,4,1,0],![1,2,0,4,3]),
  (![2,3,4,1,0],![1,4,0,2,3]),
  (![2,3,4,1,0],![4,0,1,2,3]),
  (![2,3,4,1,0],![4,2,1,0,3]),
  (![2,3,4,1,0],![4,2,3,0,1]),
  (![2,3,4,1,0],![1,4,3,0,2]),
  (![2,3,4,1,0],![4,0,3,2,1]),
  (![1,0,3,2,4],![2,3,0,1,4]),
  (![1,0,3,2,4],![2,3,1,0,4]),
  (![1,0,3,2,4],![3,2,0,1,4]),
  (![1,0,3,2,4],![3,2,1,0,4]),
  (![1,3,0,2,4],![2,0,3,1,4]),
  (![1,3,0,2,4],![3,2,1,0,4]),
  (![1,3,2,0,4],![3,0,2,1,4]),
  (![1,3,2,4,0],![3,4,2,0,1]),
  (![1,3,2,4,0],![4,0,2,1,3]),
  (![0,3,1,2,4],![0,2,3,1,4]),
  (![3,0,1,2,4],![1,2,3,0,4]),
  (![3,0,1,2,4],![2,3,0,1,4]),
  (![3,1,0,2,4],![2,1,3,0,4]),
  (![3,1,2,4,0],![4,1,2,0,3]),
  (![3,0,2,1,4],![1,3,2,0,4]),
  (![3,2,0,1,4],![2,3,1,0,4]),
  (![3,2,0,1,4],![1,0,3,2,4]),
  (![3,2,1,0,4],![2,0,3,1,4]),
  (![3,2,1,0,4],![2,3,0,1,4]),
  (![3,2,1,0,4],![1,0,3,2,4]),
  (![3,2,1,0,4],![1,3,0,2,4]),
  (![3,2,1,4,0],![2,3,4,0,1]),
  (![3,2,1,4,0],![1,3,4,0,2]),
  (![3,2,1,4,0],![2,0,4,1,3]),
  (![3,2,1,4,0],![2,4,0,1,3]),
  (![3,2,1,4,0],![2,4,3,0,1]),
  (![3,2,1,4,0],![1,0,4,2,3]),
  (![3,2,1,4,0],![1,4,0,2,3]),
  (![3,2,1,4,0],![1,4,3,0,2]),
  (![3,2,1,4,0],![4,0,3,1,2]),
  (![3,2,1,4,0],![4,3,0,1,2]),
  (![3,2,1,4,0],![4,0,3,2,1]),
  (![3,2,1,4,0],![4,3,0,2,1]),
  (![0,3,2,4,1],![0,4,2,1,3]),
  (![3,0,2,4,1],![1,4,2,0,3]),
  (![3,0,2,4,1],![4,3,2,1,0]),
  (![3,2,0,4,1],![2,3,4,1,0]),
  (![3,2,0,4,1],![1,3,4,0,2]),
  (![3,2,0,4,1],![1,3,4,2,0]),
  (![3,2,0,4,1],![2,0,4,1,3]),
  (![3,2,0,4,1],![2,4,1,0,3]),
  (![3,2,0,4,1],![2,4,3,1,0]),
  (![3,2,0,4,1],![1,0,4,2,3]),
  (![3,2,0,4,1],![4,0,1,2,3]),
  (![3,2,0,4,1],![1,4,3,0,2]),
  (![3,2,0,4,1],![1,4,3,2,0]),
  (![3,2,0,4,1],![4,0,3,1,2]),
  (![3,2,0,4,1],![4,3,1,0,2]),
  (![3,2,0,4,1],![4,3,1,2,0]),
  (![3,2,4,0,1],![2,3,1,4,0]),
  (![3,2,4,0,1],![1,0,3,4,2]),
  (![3,2,4,0,1],![1,3,0,4,2]),
  (![3,2,4,0,1],![2,0,1,4,3]),
  (![3,2,4,0,1],![2,4,0,1,3]),
  (![3,2,4,0,1],![2,4,3,1,0]),
  (![3,2,4,0,1],![1,4,0,2,3]),
  (![3,2,4,0,1],![4,0,1,2,3]),
  (![3,2,4,0,1],![1,4,3,2,0]),
  (![3,2,4,0,1],![4,0,3,1,2]),
  (![3,2,4,0,1],![4,3,0,1,2]),
  (![3,2,4,0,1],![4,3,1,2,0]),
  (![3,2,4,1,0],![2,0,3,4,1]),
  (![3,2,4,1,0],![2,3,0,4,1]),
  (![3,2,4,1,0],![1,0,3,4,2]),
  (![3,2,4,1,0],![1,3,0,4,2]),
  (![3,2,4,1,0],![2,0,1,4,3]),
  (![3,2,4,1,0],![2,4,1,0,3]),
  (![3,2,4,1,0],![2,4,3,0,1]),
  (![3,2,4,1,0],![1,4,0,2,3]),
  (![3,2,4,1,0],![4,0,1,2,3]),
  (![3,2,4,1,0],![1,4,3,0,2]),
  (![3,2,4,1,0],![4,3,1,0,2]),
  (![3,2,4,1,0],![4,0,3,2,1]),
  (![3,2,4,1,0],![4,3,0,2,1]),
  (![0,1,3,4,2],![0,1,4,2,3]),
  (![1,0,3,4,2],![2,3,4,0,1]),
  (![1,0,3,4,2],![2,3,4,1,0]),
  (![1,0,3,4,2],![3,2,4,0,1]),
  (![1,0,3,4,2],![3,2,4,1,0]),
  (![1,0,3,4,2],![3,4,1,2,0]),
  (![1,0,3,4,2],![3,4,0,2,1]),
  (![1,0,3,4,2],![2,4,0,1,3]),
  (![1,0,3,4,2],![2,4,1,0,3]),
  (![1,0,3,4,2],![4,2,0,1,3]),
  (![1,0,3,4,2],![4,2,1,0,3]),
  (![1,0,3,4,2],![4,3,1,2,0]),
  (![1,0,3,4,2],![4,3,0,2,1]),
  (![1,3,0,4,2],![3,2,4,0,1]),
  (![1,3,0,4,2],![3,2,4,1,0]),
  (![1,3,0,4,2],![3,4,1,2,0]),
  (![1,3,0,4,2],![3,0,4,2,1]),
  (![1,3,0,4,2],![2,0,4,1,3]),
  (![1,3,0,4,2],![2,4,1,0,3]),
  (![1,3,0,4,2],![2,4,3,0,1]),
  (![1,3,0,4,2],![2,4,3,1,0]),
  (![1,3,0,4,2],![4,0,1,2,3]),
  (![1,3,0,4,2],![4,2,1,0,3]),
  (![1,3,0,4,2],![4,2,3,0,1]),
  (![1,3,0,4,2],![4,2,3,1,0]),
  (![1,3,0,4,2],![4,0,3,2,1]),
  (![1,3,4,0,2],![2,0,3,4,1]),
  (![1,3,4,0,2],![3,2,1,4,0]),
  (![1,3,4,0,2],![3,2,0,4,1]),
  (![1,3,4,0,2],![3,4,1,2,0]),
  (![1,3,4,0,2],![3,4,0,2,1]),
  (![1,3,4,0,2],![2,0,1,4,3]),
  (![1,3,4,0,2],![2,4,0,1,3]),
  (![1,3,4,0,2],![2,4,3,1,0]),
  (![1,3,4,0,2],![4,0,1,2,3]),
  (![1,3,4,0,2],![4,2,0,1,3]),
  (![1,3,4,0,2],![4,2,3,1,0]),
  (![1,3,4,0,2],![4,0,3,2,1]),
  (![1,3,4,2,0],![2,0,3,4,1]),
  (![1,3,4,2,0],![3,2,0,4,1]),
  (![1,3,4,2,0],![3,0,1,4,2]),
  (![1,3,4,2,0],![3,4,0,1,2]),
  (![1,3,4,2,0],![3,4,1,0,2]),
  (![1,3,4,2,0],![2,0,1,4,3]),
  (![1,3,4,2,0],![2,4,0,1,3]),
  (![1,3,4,2,0],![2,4,1,0,3]),
  (![1,3,4,2,0],![2,4,3,0,1]),
  (![1,3,4,2,0],![4,2,0,1,3]),
  (![1,3,4,2,0],![4,2,1,0,3]),
  (![1,3,4,2,0],![4,2,3,0,1]),
  (![1,3,4,2,0],![4,0,3,1,2]),
  (![0,3,1,4,2],![0,2,4,1,3]),
  (![0,3,1,4,2],![0,4,3,2,1]),
  (![3,0,1,4,2],![2,3,4,0,1]),
  (![3,0,1,4,2],![2,3,4,1,0]),
  (![3,0,1,4,2],![1,3,4,2,0]),
  (![3,0,1,4,2],![1,2,4,0,3]),
  (![3,0,1,4,2],![2,4,0,1,3]),
  (![3,0,1,4,2],![2,4,3,0,1]),
  (![3,0,1,4,2],![2,4,3,1,0]),
  (![3,0,1,4,2],![1,4,0,2,3]),
  (![3,0,1,4,2],![4,2,0,1,3]),
  (![3,0,1,4,2],![4,2,3,0,1]),
  (![3,0,1,4,2],![4,2,3,1,0]),
  (![3,0,1,4,2],![1,4,3,2,0]),
  (![3,0,1,4,2],![4,3,0,2,1]),
  (![3,1,0,4,2],![2,1,4,0,3]),
  (![3,1,0,4,2],![4,1,3,2,0]),
  (![3,1,4,0,2],![2,1,3,4,0]),
  (![3,1,4,0,2],![2,1,0,4,3]),
  (![3,1,4,0,2],![4,1,0,2,3]),
  (![3,1,4,0,2],![4,1,3,2,0]),
  (![3,1,4,2,0],![2,1,0,4,3]),
  (![3,1,4,2,0],![4,1,3,0,2]),
  (![0,3,4,1,2],![0,2,3,4,1]),
  (![0,3,4,1,2],![0,2,1,4,3]),
  (![0,3,4,1,2],![0,4,1,2,3]),
  (![0,3,4,1,2],![0,4,3,2,1]),
  (![3,0,4,1,2],![1,2,3,4,0]),
  (![3,0,4,1,2],![2,3,1,4,0]),
  (![3,0,4,1,2],![2,3,0,4,1]),
  (![3,0,4,1,2],![1,2,0,4,3]),
  (![3,0,4,1,2],![2,4,1,0,3]),
  (![3,0,4,1,2],![2,4,3,0,1]),
  (![3,0,4,1,2],![1,4,0,2,3]),
  (![3,0,4,1,2],![4,2,1,0,3]),
  (![3,0,4,1,2],![4,2,3,0,1]),
  (![3,0,4,1,2],![1,4,3,2,0]),
  (![3,0,4,1,2],![4,3,1,2,0]),
  (![3,0,4,1,2],![4,3,0,2,1]),
  (![3,4,0,1,2],![1,2,3,4,0]),
  (![3,4,0,1,2],![2,3,1,4,0]),
  (![3,4,0,1,2],![2,0,3,4,1]),
  (![3,4,0,1,2],![2,3,4,0,1]),
  (![3,4,0,1,2],![1,3,4,2,0]),
  (![3,4,0,1,2],![1,2,4,0,3]),
  (![3,4,0,1,2],![2,0,1,4,3]),
  (![3,4,0,1,2],![1,0,4,2,3]),
  (![3,4,0,1,2],![4,0,1,2,3]),
  (![3,4,0,1,2],![4,2,1,0,3]),
  (![3,4,0,1,2],![4,2,3,0,1]),
  (![3,4,0,1,2],![4,3,1,2,0]),
  (![3,4,0,1,2],![4,0,3,2,1]),
  (![3,4,1,0,2],![1,2,3,4,0]),
  (![3,4,1,0,2],![2,0,3,4,1]),
  (![3,4,1,0,2],![2,3,0,4,1]),
  (![3,4,1,0,2],![2,3,4,1,0]),
  (![3,4,1,0,2],![1,3,4,2,0]),
  (![3,4,1,0,2],![1,2,0,4,3]),
  (![3,4,1,0,2],![2,0,4,1,3]),
  (![3,4,1,0,2],![1,0,4,2,3]),
  (![3,4,1,0,2],![4,2,0,1,3]),
  (![3,4,1,0,2],![4,2,3,1,0]),
  (![3,4,1,0,2],![4,0,3,2,1]),
  (![3,4,1,0,2],![4,3,0,2,1]),
  (![3,4,1,2,0],![2,0,3,4,1]),
  (![3,4,1,2,0],![2,3,0,4,1]),
  (![3,4,1,2,0],![2,3,4,0,1]),
  (![3,4,1,2,0],![1,0,3,4,2]),
  (![3,4,1,2,0],![1,3,0,4,2]),
  (![3,4,1,2,0],![1,3,4,0,2]),
  (![3,4,1,2,0],![1,2,0,4,3]),
  (![3,4,1,2,0],![1,2,4,0,3]),
  (![3,4,1,2,0],![2,0,4,1,3]),
  (![3,4,1,2,0],![4,2,0,1,3]),
  (![3,4,1,2,0],![4,2,3,0,1]),
  (![3,4,1,2,0],![4,0,3,1,2]),
  (![3,4,1,2,0],![4,3,0,1,2]),
  (![0,3,4,2,1],![0,2,1,4,3]),
  (![0,3,4,2,1],![0,4,3,1,2]),
  (![3,0,4,2,1],![1,2,3,4,0]),
  (![3,0,4,2,1],![2,3,1,4,0]),
  (![3,0,4,2,1],![1,3,0,4,2]),
  (![3,0,4,2,1],![1,2,0,4,3]),
  (![3,0,4,2,1],![2,4,0,1,3]),
  (![3,0,4,2,1],![2,4,1,0,3]),
  (![3,0,4,2,1],![2,4,3,1,0]),
  (![3,0,4,2,1],![4,2,0,1,3]),
  (![3,0,4,2,1],![4,2,1,0,3]),
  (![3,0,4,2,1],![4,2,3,1,0]),
  (![3,0,4,2,1],![1,4,3,0,2]),
  (![3,0,4,2,1],![4,3,0,1,2]),
  (![3,0,4,2,1],![4,3,1,0,2]),
  (![3,4,0,2,1],![1,2,3,4,0]),
  (![3,4,0,2,1],![2,3,1,4,0]),
  (![3,4,0,2,1],![2,3,4,1,0]),
  (![3,4,0,2,1],![1,0,3,4,2]),
  (![3,4,0,2,1],![1,3,4,0,2]),
  (![3,4,0,2,1],![1,2,4,0,3]),
  (![3,4,0,2,1],![2,0,1,4,3]),
  (![3,4,0,2,1],![2,0,4,1,3]),
  (![3,4,0,2,1],![4,2,1,0,3]),
  (![3,4,0,2,1],![4,2,3,1,0]),
  (![3,4,0,2,1],![4,0,3,1,2]),
  (![3,4,0,2,1],![4,3,1,0,2]),
  (![3,4,2,0,1],![1,3,2,4,0]),
  (![3,4,2,0,1],![1,0,2,4,3]),
  (![3,4,2,0,1],![4,0,2,1,3]),
  (![3,4,2,0,1],![4,3,2,1,0]),
  (![3,4,2,1,0],![1,0,2,4,3]),
  (![3,4,2,1,0],![4,3,2,0,1]),
  (![1,0,2,4,3],![3,4,2,0,1]),
  (![1,0,2,4,3],![3,4,2,1,0]),
  (![1,0,2,4,3],![4,3,2,0,1]),
  (![1,0,2,4,3],![4,3,2,1,0]),
  (![1,2,0,4,3],![2,3,4,0,1]),
  (![1,2,0,4,3],![2,3,4,1,0]),
  (![1,2,0,4,3],![3,0,4,1,2]),
  (![1,2,0,4,3],![3,4,1,0,2]),
  (![1,2,0,4,3],![3,4,1,2,0]),
  (![1,2,0,4,3],![3,0,4,2,1]),
  (![1,2,0,4,3],![2,4,3,0,1]),
  (![1,2,0,4,3],![2,4,3,1,0]),
  (![1,2,0,4,3],![4,0,3,1,2]),
  (![1,2,0,4,3],![4,3,1,0,2]),
  (![1,2,0,4,3],![4,3,1,2,0]),
  (![1,2,0,4,3],![4,0,3,2,1]),
  (![1,2,4,0,3],![2,3,1,4,0]),
  (![1,2,4,0,3],![2,0,3,4,1]),
  (![1,2,4,0,3],![2,3,0,4,1]),
  (![1,2,4,0,3],![3,0,1,4,2]),
  (![1,2,4,0,3],![3,4,0,1,2]),
  (![1,2,4,0,3],![3,4,1,2,0]),
  (![1,2,4,0,3],![3,4,0,2,1]),
  (![1,2,4,0,3],![2,4,3,1,0]),
  (![1,2,4,0,3],![4,0,3,1,2]),
  (![1,2,4,0,3],![4,3,0,1,2]),
  (![1,2,4,0,3],![4,3,1,2,0]),
  (![1,2,4,0,3],![4,0,3,2,1]),
  (![1,2,4,0,3],![4,3,0,2,1]),
  (![1,2,4,3,0],![2,4,0,3,1]),
  (![1,2,4,3,0],![4,0,1,3,2]),
  (![0,2,1,4,3],![0,3,4,1,2]),
  (![0,2,1,4,3],![0,3,4,2,1]),
  (![0,2,1,4,3],![0,4,3,1,2]),
  (![0,2,1,4,3],![0,4,3,2,1]),
  (![2,0,1,4,3],![3,2,4,0,1]),
  (![2,0,1,4,3],![3,2,4,1,0]),
  (![2,0,1,4,3],![1,3,4,0,2]),
  (![2,0,1,4,3],![1,3,4,2,0]),
  (![2,0,1,4,3],![3,4,0,1,2]),
  (![2,0,1,4,3],![3,4,0,2,1]),
  (![2,0,1,4,3],![4,2,3,0,1]),
  (![2,0,1,4,3],![4,2,3,1,0]),
  (![2,0,1,4,3],![1,4,3,0,2]),
  (![2,0,1,4,3],![1,4,3,2,0]),
  (![2,0,1,4,3],![4,3,0,1,2]),
  (![2,0,1,4,3],![4,3,0,2,1]),
  (![2,1,0,4,3],![3,1,4,0,2]),
  (![2,1,0,4,3],![3,1,4,2,0]),
  (![2,1,0,4,3],![4,1,3,0,2]),
  (![2,1,0,4,3],![4,1,3,2,0]),
  (![2,1,4,0,3],![3,1,0,4,2]),
  (![2,1,4,0,3],![4,1,3,2,0]),
  (![2,1,4,3,0],![4,1,0,3,2]),
  (![0,2,4,1,3],![0,3,1,4,2]),
  (![0,2,4,1,3],![0,4,3,2,1]),
  (![2,0,4,1,3],![1,2,3,4,0]),
  (![2,0,4,1,3],![3,2,1,4,0]),
  (![2,0,4,1,3],![3,2,0,4,1]),
  (![2,0,4,1,3],![1,3,0,4,2]),
  (![2,0,4,1,3],![3,4,1,0,2]),
  (![2,0,4,1,3],![3,4,1,2,0]),
  (![2,0,4,1,3],![3,4,0,2,1]),
  (![2,0,4,1,3],![4,2,3,0,1]),
  (![2,0,4,1,3],![1,4,3,0,2]),
  (![2,0,4,1,3],![1,4,3,2,0]),
  (![2,0,4,1,3],![4,3,1,0,2]),
  (![2,0,4,1,3],![4,3,1,2,0]),
  (![2,0,4,1,3],![4,3,0,2,1]),
  (![2,4,0,1,3],![1,2,3,4,0]),
  (![2,4,0,1,3],![3,2,1,4,0]),
  (![2,4,0,1,3],![3,2,4,0,1]),
  (![2,4,0,1,3],![1,0,3,4,2]),
  (![2,4,0,1,3],![1,3,4,0,2]),
  (![2,4,0,1,3],![1,3,4,2,0]),
  (![2,4,0,1,3],![3,0,1,4,2]),
  (![2,4,0,1,3],![3,0,4,2,1]),
  (![2,4,0,1,3],![4,2,3,0,1]),
  (![2,4,0,1,3],![4,3,1,0,2]),
  (![2,4,0,1,3],![4,3,1,2,0]),
  (![2,4,0,1,3],![4,0,3,2,1]),
  (![2,4,1,0,3],![1,2,3,4,0]),
  (![2,4,1,0,3],![3,2,0,4,1]),
  (![2,4,1,0,3],![3,2,4,1,0]),
  (![2,4,1,0,3],![1,0,3,4,2]),
  (![2,4,1,0,3],![1,3,0,4,2]),
  (![2,4,1,0,3],![1,3,4,2,0]),
  (![2,4,1,0,3],![3,0,4,1,2]),
  (![2,4,1,0,3],![3,0,4,2,1]),
  (![2,4,1,0,3],![4,2,3,1,0]),
  (![2,4,1,0,3],![4,0,3,1,2]),
  (![2,4,1,0,3],![4,3,0,1,2]),
  (![2,4,1,0,3],![4,0,3,2,1]),
  (![2,4,1,0,3],![4,3,0,2,1]),
  (![2,4,1,3,0],![4,2,0,3,1]),
  (![2,4,1,3,0],![1,0,4,3,2]),
  (![0,2,4,3,1],![0,4,1,3,2]),
  (![2,0,4,3,1],![4,2,1,3,0]),
  (![2,0,4,3,1],![1,4,0,3,2]),
  (![2,4,0,3,1],![1,2,4,3,0]),
  (![2,4,0,3,1],![4,2,1,3,0]),
  (![2,4,0,3,1],![1,0,4,3,2]),
  (![2,4,0,3,1],![4,0,1,3,2]),
  (![2,4,3,0,1],![3,2,1,4,0]),
  (![2,4,3,0,1],![3,2,4,1,0]),
  (![2,4,3,0,1],![1,3,0,4,2]),
  (![2,4,3,0,1],![1,3,4,2,0]),
  (![2,4,3,0,1],![3,0,1,4,2]),
  (![2,4,3,0,1],![3,0,4,1,2]),
  (![2,4,3,0,1],![1,2,0,4,3]),
  (![2,4,3,0,1],![1,0,4,2,3]),
  (![2,4,3,0,1],![4,0,1,2,3]),
  (![2,4,3,0,1],![4,2,0,1,3]),
  (![2,4,3,0,1],![4,3,0,1,2]),
  (![2,4,3,0,1],![4,3,1,2,0]),
  (![2,4,3,1,0],![3,2,0,4,1]),
  (![2,4,3,1,0],![3,2,4,0,1]),
  (![2,4,3,1,0],![1,3,0,4,2]),
  (![2,4,3,1,0],![1,3,4,0,2]),
  (![2,4,3,1,0],![3,0,1,4,2]),
  (![2,4,3,1,0],![3,0,4,2,1]),
  (![2,4,3,1,0],![1,2,0,4,3]),
  (![2,4,3,1,0],![1,2,4,0,3]),
  (![2,4,3,1,0],![1,0,4,2,3]),
  (![2,4,3,1,0],![4,0,1,2,3]),
  (![2,4,3,1,0],![4,2,1,0,3]),
  (![2,4,3,1,0],![4,3,1,0,2]),
  (![2,4,3,1,0],![4,3,0,2,1]),
  (![0,1,4,2,3],![0,1,3,4,2]),
  (![1,0,4,2,3],![2,3,1,4,0]),
  (![1,0,4,2,3],![2,3,0,4,1]),
  (![1,0,4,2,3],![3,2,1,4,0]),
  (![1,0,4,2,3],![3,2,0,4,1]),
  (![1,0,4,2,3],![3,4,0,1,2]),
  (![1,0,4,2,3],![3,4,1,0,2]),
  (![1,0,4,2,3],![2,4,3,0,1]),
  (![1,0,4,2,3],![2,4,3,1,0]),
  (![1,0,4,2,3],![4,2,3,0,1]),
  (![1,0,4,2,3],![4,2,3,1,0]),
  (![1,0,4,2,3],![4,3,0,1,2]),
  (![1,0,4,2,3],![4,3,1,0,2]),
  (![1,4,0,2,3],![2,3,1,4,0]),
  (![1,4,0,2,3],![2,0,3,4,1]),
  (![1,4,0,2,3],![2,3,4,0,1]),
  (![1,4,0,2,3],![2,3,4,1,0]),
  (![1,4,0,2,3],![3,2,1,4,0]),
  (![1,4,0,2,3],![3,2,4,0,1]),
  (![1,4,0,2,3],![3,2,4,1,0]),
  (![1,4,0,2,3],![3,0,1,4,2]),
  (![1,4,0,2,3],![3,0,4,1,2]),
  (![1,4,0,2,3],![4,2,3,0,1]),
  (![1,4,0,2,3],![4,2,3,1,0]),
  (![1,4,0,2,3],![4,0,3,1,2]),
  (![1,4,0,2,3],![4,3,1,0,2]),
  (![1,4,2,0,3],![3,0,2,4,1]),
  (![1,4,2,0,3],![4,3,2,1,0]),
  (![1,4,2,3,0],![4,0,2,3,1]),
  (![0,4,1,2,3],![0,2,3,4,1]),
  (![0,4,1,2,3],![0,3,4,1,2]),
  (![4,0,1,2,3],![1,2,3,4,0]),
  (![4,0,1,2,3],![2,3,0,4,1]),
  (![4,0,1,2,3],![2,3,4,0,1]),
  (![4,0,1,2,3],![2,3,4,1,0]),
  (![4,0,1,2,3],![3,2,0,4,1]),
  (![4,0,1,2,3],![3,2,4,0,1]),
  (![4,0,1,2,3],![3,2,4,1,0]),
  (![4,0,1,2,3],![1,3,0,4,2]),
  (![4,0,1,2,3],![1,3,4,0,2]),
  (![4,0,1,2,3],![3,4,0,1,2]),
  (![4,0,1,2,3],![2,4,3,0,1]),
  (![4,0,1,2,3],![2,4,3,1,0]),
  (![4,0,1,2,3],![1,4,3,0,2]),
  (![4,1,0,2,3],![2,1,3,4,0]),
  (![4,1,0,2,3],![3,1,4,0,2]),
  (![4,1,2,0,3],![3,1,2,4,0]),
  (![0,4,2,1,3],![0,3,2,4,1]),
  (![4,0,2,1,3],![1,3,2,4,0]),
  (![4,0,2,1,3],![3,4,2,0,1]),
  (![4,2,0,1,3],![2,3,1,4,0]),
  (![4,2,0,1,3],![2,0,3,4,1]),
  (![4,2,0,1,3],![2,3,4,0,1]),
  (![4,2,0,1,3],![1,0,3,4,2]),
  (![4,2,0,1,3],![1,3,4,0,2]),
  (![4,2,0,1,3],![1,3,4,2,0]),
  (![4,2,0,1,3],![3,0,1,4,2]),
  (![4,2,0,1,3],![3,4,1,0,2]),
  (![4,2,0,1,3],![3,4,1,2,0]),
  (![4,2,0,1,3],![3,0,4,2,1]),
  (![4,2,0,1,3],![2,4,3,0,1]),
  (![4,2,0,1,3],![1,4,3,0,2]),
  (![4,2,0,1,3],![1,4,3,2,0]),
  (![4,2,1,0,3],![2,0,3,4,1]),
  (![4,2,1,0,3],![2,3,0,4,1]),
  (![4,2,1,0,3],![2,3,4,1,0]),
  (![4,2,1,0,3],![1,0,3,4,2]),
  (![4,2,1,0,3],![1,3,0,4,2]),
  (![4,2,1,0,3],![1,3,4,2,0]),
  (![4,2,1,0,3],![3,0,4,1,2]),
  (![4,2,1,0,3],![3,4,0,1,2]),
  (![4,2,1,0,3],![3,0,4,2,1]),
  (![4,2,1,0,3],![3,4,0,2,1]),
  (![4,2,1,0,3],![2,4,3,1,0]),
  (![4,2,1,0,3],![1,4,3,2,0]),
  (![4,2,1,3,0],![2,0,4,3,1]),
  (![4,2,1,3,0],![2,4,0,3,1]),
  (![4,2,1,3,0],![1,0,4,3,2]),
  (![4,2,1,3,0],![1,4,0,3,2]),
  (![4,0,2,3,1],![1,4,2,3,0]),
  (![4,2,0,3,1],![2,4,1,3,0]),
  (![4,2,0,3,1],![1,0,4,3,2]),
  (![4,2,3,0,1],![2,3,1,4,0]),
  (![4,2,3,0,1],![2,3,4,1,0]),
  (![4,2,3,0,1],![1,3,0,4,2]),
  (![4,2,3,0,1],![1,3,4,2,0]),
  (![4,2,3,0,1],![3,0,1,4,2]),
  (![4,2,3,0,1],![3,0,4,1,2]),
  (![4,2,3,0,1],![3,4,0,1,2]),
  (![4,2,3,0,1],![3,4,1,2,0]),
  (![4,2,3,0,1],![2,0,1,4,3]),
  (![4,2,3,0,1],![2,0,4,1,3]),
  (![4,2,3,0,1],![2,4,0,1,3]),
  (![4,2,3,0,1],![1,0,4,2,3]),
  (![4,2,3,0,1],![1,4,0,2,3]),
  (![4,2,3,1,0],![2,3,0,4,1]),
  (![4,2,3,1,0],![2,3,4,0,1]),
  (![4,2,3,1,0],![1,3,0,4,2]),
  (![4,2,3,1,0],![1,3,4,0,2]),
  (![4,2,3,1,0],![3,0,1,4,2]),
  (![4,2,3,1,0],![3,4,1,0,2]),
  (![4,2,3,1,0],![3,0,4,2,1]),
  (![4,2,3,1,0],![3,4,0,2,1]),
  (![4,2,3,1,0],![2,0,1,4,3]),
  (![4,2,3,1,0],![2,4,1,0,3]),
  (![4,2,3,1,0],![1,0,4,2,3]),
  (![4,2,3,1,0],![1,4,0,2,3]),
  (![1,0,4,3,2],![2,4,1,3,0]),
  (![1,0,4,3,2],![2,4,0,3,1]),
  (![1,0,4,3,2],![4,2,1,3,0]),
  (![1,0,4,3,2],![4,2,0,3,1]),
  (![1,4,0,3,2],![2,0,4,3,1]),
  (![1,4,0,3,2],![4,2,1,3,0]),
  (![1,4,3,0,2],![2,3,1,4,0]),
  (![1,4,3,0,2],![2,3,0,4,1]),
  (![1,4,3,0,2],![2,3,4,1,0]),
  (![1,4,3,0,2],![3,2,1,4,0]),
  (![1,4,3,0,2],![3,2,0,4,1]),
  (![1,4,3,0,2],![3,2,4,1,0]),
  (![1,4,3,0,2],![3,0,4,2,1]),
  (![1,4,3,0,2],![2,0,1,4,3]),
  (![1,4,3,0,2],![2,0,4,1,3]),
  (![1,4,3,0,2],![4,0,1,2,3]),
  (![1,4,3,0,2],![4,2,0,1,3]),
  (![1,4,3,0,2],![4,3,1,2,0]),
  (![1,4,3,0,2],![4,3,0,2,1]),
  (![1,4,3,2,0],![2,3,0,4,1]),
  (![1,4,3,2,0],![2,3,4,0,1]),
  (![1,4,3,2,0],![3,2,0,4,1]),
  (![1,4,3,2,0],![3,2,4,0,1]),
  (![1,4,3,2,0],![3,0,1,4,2]),
  (![1,4,3,2,0],![3,0,4,1,2]),
  (![1,4,3,2,0],![2,0,1,4,3]),
  (![1,4,3,2,0],![2,0,4,1,3]),
  (![1,4,3,2,0],![4,2,0,1,3]),
  (![1,4,3,2,0],![4,2,1,0,3]),
  (![1,4,3,2,0],![4,3,0,1,2]),
  (![1,4,3,2,0],![4,3,1,0,2]),
  (![0,4,1,3,2],![0,2,4,3,1]),
  (![4,0,1,3,2],![1,2,4,3,0]),
  (![4,0,1,3,2],![2,4,0,3,1]),
  (![4,1,0,3,2],![2,1,4,3,0]),
  (![4,1,3,0,2],![3,1,4,2,0]),
  (![4,1,3,0,2],![2,1,0,4,3]),
  (![4,1,3,2,0],![3,1,0,4,2]),
  (![4,1,3,2,0],![3,1,4,0,2]),
  (![4,1,3,2,0],![2,1,0,4,3]),
  (![4,1,3,2,0],![2,1,4,0,3]),
  (![0,4,3,1,2],![0,3,4,2,1]),
  (![0,4,3,1,2],![0,2,1,4,3]),
  (![4,0,3,1,2],![2,3,1,4,0]),
  (![4,0,3,1,2],![2,3,0,4,1]),
  (![4,0,3,1,2],![2,3,4,0,1]),
  (![4,0,3,1,2],![3,2,1,4,0]),
  (![4,0,3,1,2],![3,2,0,4,1]),
  (![4,0,3,1,2],![3,2,4,0,1]),
  (![4,0,3,1,2],![1,3,4,2,0]),
  (![4,0,3,1,2],![3,4,1,2,0]),
  (![4,0,3,1,2],![3,4,0,2,1]),
  (![4,0,3,1,2],![1,2,0,4,3]),
  (![4,0,3,1,2],![1,2,4,0,3]),
  (![4,0,3,1,2],![2,4,1,0,3]),
  (![4,0,3,1,2],![1,4,0,2,3]),
  (![4,3,0,1,2],![1,2,3,4,0]),
  (![4,3,0,1,2],![2,0,3,4,1]),
  (![4,3,0,1,2],![3,2,1,4,0]),
  (![4,3,0,1,2],![3,2,4,0,1]),
  (![4,3,0,1,2],![3,4,1,2,0]),
  (![4,3,0,1,2],![3,0,4,2,1]),
  (![4,3,0,1,2],![1,2,4,0,3]),
  (![4,3,0,1,2],![2,0,1,4,3]),
  (![4,3,0,1,2],![2,4,1,0,3]),
  (![4,3,0,1,2],![2,4,3,0,1]),
  (![4,3,0,1,2],![1,0,4,2,3]),
  (![4,3,0,1,2],![1,4,3,2,0]),
  (![4,3,1,0,2],![1,2,3,4,0]),
  (![4,3,1,0,2],![2,0,3,4,1]),
  (![4,3,1,0,2],![3,2,0,4,1]),
  (![4,3,1,0,2],![3,2,4,1,0]),
  (![4,3,1,0,2],![3,0,4,2,1]),
  (![4,3,1,0,2],![3,4,0,2,1]),
  (![4,3,1,0,2],![1,2,0,4,3]),
  (![4,3,1,0,2],![2,0,4,1,3]),
  (![4,3,1,0,2],![2,4,0,1,3]),
  (![4,3,1,0,2],![2,4,3,1,0]),
  (![4,3,1,0,2],![1,0,4,2,3]),
  (![4,3,1,0,2],![1,4,0,2,3]),
  (![4,3,1,0,2],![1,4,3,2,0]),
  (![4,3,1,2,0],![2,0,3,4,1]),
  (![4,3,1,2,0],![3,2,0,4,1]),
  (![4,3,1,2,0],![3,2,4,0,1]),
  (![4,3,1,2,0],![1,0,3,4,2]),
  (![4,3,1,2,0],![3,0,4,1,2]),
  (![4,3,1,2,0],![3,4,0,1,2]),
  (![4,3,1,2,0],![1,2,0,4,3]),
  (![4,3,1,2,0],![1,2,4,0,3]),
  (![4,3,1,2,0],![2,0,4,1,3]),
  (![4,3,1,2,0],![2,4,0,1,3]),
  (![4,3,1,2,0],![2,4,3,0,1]),
  (![4,3,1,2,0],![1,4,3,0,2]),
  (![0,4,3,2,1],![0,3,1,4,2]),
  (![0,4,3,2,1],![0,3,4,1,2]),
  (![0,4,3,2,1],![0,2,1,4,3]),
  (![0,4,3,2,1],![0,2,4,1,3]),
  (![4,0,3,2,1],![2,3,1,4,0]),
  (![4,0,3,2,1],![2,3,4,1,0]),
  (![4,0,3,2,1],![3,2,1,4,0]),
  (![4,0,3,2,1],![3,2,4,1,0]),
  (![4,0,3,2,1],![1,3,0,4,2]),
  (![4,0,3,2,1],![1,3,4,0,2]),
  (![4,0,3,2,1],![3,4,0,1,2]),
  (![4,0,3,2,1],![3,4,1,0,2]),
  (![4,0,3,2,1],![1,2,0,4,3]),
  (![4,0,3,2,1],![1,2,4,0,3]),
  (![4,0,3,2,1],![2,4,0,1,3]),
  (![4,0,3,2,1],![2,4,1,0,3]),
  (![4,3,0,2,1],![1,2,3,4,0]),
  (![4,3,0,2,1],![3,2,1,4,0]),
  (![4,3,0,2,1],![3,2,4,1,0]),
  (![4,3,0,2,1],![1,0,3,4,2]),
  (![4,3,0,2,1],![3,0,1,4,2]),
  (![4,3,0,2,1],![3,0,4,1,2]),
  (![4,3,0,2,1],![3,4,1,0,2]),
  (![4,3,0,2,1],![1,2,4,0,3]),
  (![4,3,0,2,1],![2,0,1,4,3]),
  (![4,3,0,2,1],![2,0,4,1,3]),
  (![4,3,0,2,1],![2,4,1,0,3]),
  (![4,3,0,2,1],![2,4,3,1,0]),
  (![4,3,0,2,1],![1,4,3,0,2]),
  (![4,3,2,0,1],![3,4,2,1,0]),
  (![4,3,2,0,1],![1,0,2,4,3]),
  (![4,3,2,1,0],![3,0,2,4,1]),
  (![4,3,2,1,0],![3,4,2,0,1]),
  (![4,3,2,1,0],![1,0,2,4,3]),
  (![4,3,2,1,0],![1,4,2,0,3])]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
lemma pool_mem (p s : Perm) (ok : fitsPair anchor (p,s) = true) :
    ((⇑p,⇑s) : Row) ∈ pool := by
  rw [← matchPool_sound candidates pool (by decide +kernel)]
  exact candidates_mem p s ok
end ThreeTail.Orb

namespace ThreeTail.Orb
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def reps0 : List Block := [
  [anchor]]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def reps1 : List Block := [
  [anchor,(![0,1,3,4,2],![0,1,4,2,3])],
  [anchor,(![0,2,1,4,3],![0,3,4,1,2])],
  [anchor,(![0,2,1,4,3],![0,3,4,2,1])],
  [anchor,(![0,2,3,4,1],![0,3,4,1,2])],
  [anchor,(![0,2,3,4,1],![0,4,1,2,3])],
  [anchor,(![1,0,3,4,2],![2,3,4,0,1])],
  [anchor,(![1,0,3,4,2],![2,3,4,1,0])],
  [anchor,(![1,2,3,4,0],![2,0,4,1,3])],
  [anchor,(![1,2,3,4,0],![2,3,4,0,1])],
  [anchor,(![1,2,3,4,0],![2,4,0,1,3])],
  [anchor,(![1,2,3,4,0],![3,4,0,1,2])],
  [anchor,(![1,2,3,4,0],![4,0,1,2,3])]]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def reps2 : List Block := [
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![0,2,1,4,3],![0,4,3,2,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,0,4,2,3],![2,3,0,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,0,4,2,3],![2,3,1,4,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,3,4],![2,0,1,3,4])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![3,4,1,2,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,0,4,3],![4,0,3,2,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,4,0,3],![2,0,3,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![1,2,4,0,3],![2,4,3,1,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,0,1,4],![1,2,3,0,4])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![1,0,3,4,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![1,2,3,4,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,0,1],![4,2,3,1,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,1,0],![1,0,3,4,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,1,3,4,2],![0,1,4,2,3]),(![2,3,4,1,0],![4,2,3,0,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![1,0,3,2,4],![3,2,1,0,4])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,1,2]),(![1,3,4,2,0],![2,0,3,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,3,2,4],![3,2,0,1,4])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![2,4,3,0,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,2,3],![3,2,0,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,0,4,3,2],![2,4,1,3,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,2,3,0,4],![2,3,0,1,4])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,0,2],![2,4,3,1,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,2,0],![2,0,1,4,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,1,4,3],![0,3,4,2,1]),(![1,3,4,2,0],![2,4,0,1,3])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,3,4,1,2]),(![1,0,4,2,3],![3,2,0,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,3,4,1,2]),(![1,2,4,0,3],![4,3,0,2,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,0,4,2],![4,2,3,1,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,4,0,2],![3,2,0,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,3,4,1,2]),(![1,3,4,0,2],![4,0,3,2,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,3,4,1,2]),(![1,4,0,3,2],![4,2,1,3,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,4,1,2,3]),(![1,0,4,2,3],![4,3,0,1,2])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,4,1,2,3]),(![1,2,4,0,3],![2,4,3,1,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,4,1,2,3]),(![1,3,4,0,2],![2,0,3,4,1])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,4,1,2,3]),(![1,3,4,0,2],![4,2,3,1,0])],
  [(![0,1,2,3,4],![0,1,2,3,4]),(![0,2,3,4,1],![0,4,1,2,3]),(![1,4,0,3,2],![2,0,4,3,1])]]

end ThreeTail.Orb

namespace ThreeTail.Orb

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb000 : Block := [anchor]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb000data : List Witness := [
  .inr (0,0,![3,4,0,1,2]),
  .inr (3,0,![4,0,1,2,3]),
  .inr (4,0,![4,0,1,2,3]),
  .inr (8,0,![0,1,2,3,4]),
  .inr (9,0,![2,3,4,0,1]),
  .inr (10,0,![0,1,2,3,4]),
  .inr (9,0,![3,4,0,1,2]),
  .inr (7,0,![2,3,4,0,1]),
  .inr (9,0,![4,0,1,2,3]),
  .inr (7,0,![0,1,2,3,4]),
  .inr (9,0,![0,1,2,3,4]),
  .inr (7,0,![3,4,0,1,2]),
  .inr (11,0,![0,1,2,3,4]),
  .inr (9,0,![1,2,3,4,0]),
  .inr (7,0,![1,2,3,4,0]),
  .inr (7,0,![4,0,1,2,3]),
  .inr (0,0,![3,4,0,2,1]),
  .inr (0,0,![1,4,0,2,3]),
  .inr (3,0,![1,0,2,3,4]),
  .inr (4,0,![1,0,2,3,4]),
  .inr (0,0,![0,4,1,2,3]),
  .inr (4,0,![4,0,2,3,1]),
  .inr (3,0,![4,0,2,3,1]),
  .inr (2,0,![4,0,2,1,3]),
  .inr (1,0,![4,0,2,1,3]),
  .inr (2,0,![4,0,2,3,1]),
  .inr (1,0,![4,0,2,3,1]),
  .inr (3,0,![4,0,2,1,3]),
  .inr (4,0,![4,0,2,1,3]),
  .inr (9,0,![3,4,0,2,1]),
  .inr (9,0,![4,0,2,1,3]),
  .inr (7,0,![1,3,4,0,2]),
  .inr (10,0,![0,2,1,3,4]),
  .inr (9,0,![1,3,4,0,2]),
  .inr (7,0,![3,4,0,2,1]),
  .inr (9,0,![0,2,1,3,4]),
  .inr (7,0,![0,2,1,3,4]),
  .inr (11,0,![0,2,1,3,4]),
  .inr (7,0,![2,1,3,4,0]),
  .inr (8,0,![0,2,1,3,4]),
  .inr (7,0,![4,0,2,1,3]),
  .inr (9,0,![2,1,3,4,0]),
  .inr (3,0,![0,1,2,3,4]),
  .inr (4,0,![0,1,2,3,4]),
  .inr (8,0,![0,2,3,4,1]),
  .inr (9,0,![2,3,4,1,0]),
  .inr (7,0,![2,3,4,1,0]),
  .inr (7,0,![0,2,3,4,1]),
  .inr (9,0,![0,2,3,4,1]),
  .inr (7,0,![4,1,0,2,3]),
  .inr (7,0,![1,0,2,3,4]),
  .inr (11,0,![0,2,3,4,1]),
  .inr (7,0,![3,4,1,0,2]),
  .inr (9,0,![1,0,2,3,4]),
  .inr (9,0,![3,4,1,0,2]),
  .inr (10,0,![0,2,3,4,1]),
  .inr (9,0,![4,1,0,2,3]),
  .inr (5,0,![0,2,3,4,1]),
  .inr (6,0,![0,2,3,4,1]),
  .inr (6,0,![2,0,1,3,4]),
  .inr (5,0,![2,0,1,3,4]),
  .inr (5,0,![2,0,4,1,3]),
  .inr (6,0,![2,0,4,1,3]),
  .inr (5,0,![0,2,4,1,3]),
  .inr (6,0,![0,2,4,1,3]),
  .inr (6,0,![2,0,3,4,1]),
  .inr (5,0,![0,2,1,3,4]),
  .inr (6,0,![0,2,1,3,4]),
  .inr (5,0,![2,0,3,4,1]),
  .inr (10,0,![0,2,4,1,3]),
  .inr (9,0,![2,4,1,3,0]),
  .inr (9,0,![1,3,0,2,4]),
  .inr (7,0,![2,4,1,3,0]),
  .inr (11,0,![0,2,4,1,3]),
  .inr (7,0,![3,0,2,4,1]),
  .inr (9,0,![4,1,3,0,2]),
  .inr (7,0,![4,1,3,0,2]),
  .inr (8,0,![0,2,4,1,3]),
  .inr (7,0,![0,2,4,1,3]),
  .inr (9,0,![0,2,4,1,3]),
  .inr (9,0,![3,0,2,4,1]),
  .inr (7,0,![1,3,0,2,4]),
  .inr (5,0,![1,3,2,4,0]),
  .inr (6,0,![3,1,4,0,2]),
  .inr (5,0,![3,1,4,0,2]),
  .inr (6,0,![1,3,4,0,2]),
  .inr (6,0,![3,1,2,4,0]),
  .inr (6,0,![1,3,2,4,0]),
  .inr (5,0,![3,1,2,4,0]),
  .inr (5,0,![1,3,0,2,4]),
  .inr (6,0,![3,1,0,2,4]),
  .inr (5,0,![3,1,0,2,4]),
  .inr (5,0,![1,3,4,0,2]),
  .inr (6,0,![1,3,0,2,4]),
  .inr (1,0,![4,0,1,2,3]),
  .inr (2,0,![4,0,1,2,3]),
  .inr (2,0,![4,0,1,3,2]),
  .inr (1,0,![4,0,1,3,2]),
  .inr (4,0,![4,0,1,3,2]),
  .inr (3,0,![4,0,1,3,2]),
  .inr (0,0,![2,4,0,1,3]),
  .inr (3,0,![2,0,1,3,4]),
  .inr (4,0,![2,0,1,3,4]),
  .inr (0,0,![0,4,1,3,2]),
  .inr (4,0,![4,0,3,2,1]),
  .inr (3,0,![4,0,3,2,1]),
  .inr (0,0,![1,4,0,3,2]),
  .inr (0,0,![1,2,0,3,4]),
  .inr (0,0,![2,4,0,3,1]),
  .inr (4,0,![4,0,3,1,2]),
  .inr (3,0,![4,0,3,1,2]),
  .inr (2,0,![4,0,3,2,1]),
  .inr (1,0,![4,0,3,2,1]),
  .inr (1,0,![4,0,3,1,2]),
  .inr (2,0,![4,0,3,1,2]),
  .inr (5,0,![1,2,3,4,0]),
  .inr (6,0,![1,2,3,4,0]),
  .inr (5,0,![2,1,4,0,3]),
  .inr (6,0,![1,2,4,0,3]),
  .inr (6,0,![2,1,3,4,0]),
  .inr (6,0,![2,1,4,0,3]),
  .inr (5,0,![1,2,4,0,3]),
  .inr (5,0,![2,1,3,4,0]),
  .inr (5,0,![1,2,0,3,4]),
  .inr (6,0,![2,1,0,3,4]),
  .inr (6,0,![1,2,0,3,4]),
  .inr (5,0,![2,1,0,3,4]),
  .inr (0,0,![0,2,1,3,4]),
  .inr (4,0,![2,0,3,4,1]),
  .inr (3,0,![2,0,3,4,1]),
  .inr (9,0,![3,4,1,2,0]),
  .inr (9,0,![4,1,2,0,3]),
  .inr (10,0,![0,3,4,1,2]),
  .inr (7,0,![3,4,1,2,0]),
  .inr (11,0,![0,3,4,1,2]),
  .inr (7,0,![2,0,3,4,1]),
  .inr (9,0,![1,2,0,3,4]),
  .inr (7,0,![1,2,0,3,4]),
  .inr (7,0,![4,1,2,0,3]),
  .inr (9,0,![2,0,3,4,1]),
  .inr (8,0,![0,3,4,1,2]),
  .inr (7,0,![0,3,4,1,2]),
  .inr (9,0,![0,3,4,1,2]),
  .inr (5,0,![0,3,2,4,1]),
  .inr (6,0,![3,0,4,1,2]),
  .inr (5,0,![3,0,4,1,2]),
  .inr (6,0,![0,3,2,4,1]),
  .inr (6,0,![3,0,1,2,4]),
  .inr (5,0,![3,0,1,2,4]),
  .inr (5,0,![0,3,1,2,4]),
  .inr (5,0,![3,0,2,4,1]),
  .inr (6,0,![0,3,1,2,4]),
  .inr (5,0,![0,3,4,1,2]),
  .inr (6,0,![0,3,4,1,2]),
  .inr (6,0,![3,0,2,4,1]),
  .inr (10,0,![0,3,1,2,4]),
  .inr (9,0,![2,4,0,3,1]),
  .inr (9,0,![0,3,1,2,4]),
  .inr (7,0,![2,4,0,3,1]),
  .inr (9,0,![4,0,3,1,2]),
  .inr (7,0,![1,2,4,0,3]),
  .inr (9,0,![1,2,4,0,3]),
  .inr (8,0,![0,3,1,2,4]),
  .inr (7,0,![4,0,3,1,2]),
  .inr (7,0,![0,3,1,2,4]),
  .inr (11,0,![0,3,1,2,4]),
  .inr (9,0,![3,1,2,4,0]),
  .inr (7,0,![3,1,2,4,0]),
  .inr (0,0,![0,1,2,3,4]),
  .inr (5,0,![0,1,2,3,4]),
  .inr (6,0,![0,1,2,3,4]),
  .inr (6,0,![1,0,2,3,4]),
  .inr (5,0,![1,0,2,3,4]),
  .inr (5,0,![0,1,3,4,2]),
  .inr (6,0,![0,1,3,4,2]),
  .inr (6,0,![1,0,4,2,3]),
  .inr (5,0,![1,0,4,2,3]),
  .inr (5,0,![0,1,4,2,3]),
  .inr (6,0,![0,1,4,2,3]),
  .inr (6,0,![1,0,3,4,2]),
  .inr (5,0,![1,0,3,4,2]),
  .inr (9,0,![0,1,3,4,2]),
  .inr (7,0,![4,2,0,1,3]),
  .inr (8,0,![0,1,3,4,2]),
  .inr (7,0,![0,1,3,4,2]),
  .inr (11,0,![0,1,3,4,2]),
  .inr (7,0,![2,0,1,3,4]),
  .inr (9,0,![1,3,4,2,0]),
  .inr (7,0,![1,3,4,2,0]),
  .inr (7,0,![3,4,2,0,1]),
  .inr (9,0,![2,0,1,3,4]),
  .inr (10,0,![0,1,3,4,2]),
  .inr (9,0,![4,2,0,1,3]),
  .inr (9,0,![3,4,2,0,1]),
  .inr (5,0,![4,2,1,3,0]),
  .inr (6,0,![4,2,0,1,3]),
  .inr (5,0,![2,4,0,1,3]),
  .inr (5,0,![4,2,0,1,3]),
  .inr (6,0,![2,4,0,1,3]),
  .inr (6,0,![2,4,1,3,0]),
  .inr (6,0,![4,2,3,0,1]),
  .inr (5,0,![2,4,3,0,1]),
  .inr (5,0,![2,4,1,3,0]),
  .inr (5,0,![4,2,3,0,1]),
  .inr (6,0,![2,4,3,0,1]),
  .inr (6,0,![4,2,1,3,0]),
  .inr (7,0,![3,2,4,0,1]),
  .inr (8,0,![0,1,3,2,4]),
  .inr (7,0,![0,1,3,2,4]),
  .inr (7,0,![2,4,0,1,3]),
  .inr (9,0,![0,1,3,2,4]),
  .inr (9,0,![3,2,4,0,1]),
  .inr (9,0,![2,4,0,1,3]),
  .inr (10,0,![0,1,3,2,4]),
  .inr (9,0,![4,0,1,3,2]),
  .inr (7,0,![1,3,2,4,0]),
  .inr (9,0,![1,3,2,4,0]),
  .inr (7,0,![4,0,1,3,2]),
  .inr (11,0,![0,1,3,2,4]),
  .inr (4,0,![0,1,3,4,2]),
  .inr (3,0,![0,1,3,4,2]),
  .inr (7,0,![4,2,1,0,3]),
  .inr (9,0,![1,0,3,4,2]),
  .inr (7,0,![1,0,3,4,2]),
  .inr (11,0,![0,3,4,2,1]),
  .inr (9,0,![2,1,0,3,4]),
  .inr (9,0,![4,2,1,0,3]),
  .inr (10,0,![0,3,4,2,1]),
  .inr (7,0,![3,4,2,1,0]),
  .inr (7,0,![2,1,0,3,4]),
  .inr (7,0,![0,3,4,2,1]),
  .inr (9,0,![0,3,4,2,1]),
  .inr (9,0,![3,4,2,1,0]),
  .inr (8,0,![0,3,4,2,1]),
  .inr (4,0,![1,0,3,4,2]),
  .inr (3,0,![1,0,3,4,2]),
  .inr (2,0,![1,0,3,2,4]),
  .inr (1,0,![1,0,3,2,4]),
  .inr (2,0,![1,0,3,4,2]),
  .inr (1,0,![1,0,3,4,2]),
  .inr (3,0,![1,0,3,2,4]),
  .inr (4,0,![1,0,3,2,4]),
  .inr (2,0,![0,1,3,2,4]),
  .inr (1,0,![0,1,3,2,4]),
  .inr (2,0,![0,1,3,4,2]),
  .inr (1,0,![0,1,3,4,2]),
  .inr (5,0,![4,2,0,3,1]),
  .inr (5,0,![2,4,1,0,3]),
  .inr (6,0,![4,2,1,0,3]),
  .inr (6,0,![2,4,0,3,1]),
  .inr (5,0,![4,2,3,1,0]),
  .inr (6,0,![2,4,3,1,0]),
  .inr (5,0,![2,4,0,3,1]),
  .inr (6,0,![4,2,3,1,0]),
  .inr (5,0,![2,4,3,1,0]),
  .inr (6,0,![4,2,0,3,1]),
  .inr (6,0,![2,4,1,0,3]),
  .inr (5,0,![4,2,1,0,3]),
  .inr (8,0,![0,3,1,4,2]),
  .inr (7,0,![3,1,4,2,0]),
  .inr (7,0,![2,0,3,1,4]),
  .inr (11,0,![0,3,1,4,2]),
  .inr (7,0,![4,2,0,3,1]),
  .inr (7,0,![0,3,1,4,2]),
  .inr (9,0,![3,1,4,2,0]),
  .inr (9,0,![0,3,1,4,2]),
  .inr (10,0,![0,3,1,4,2]),
  .inr (9,0,![1,4,2,0,3]),
  .inr (7,0,![1,4,2,0,3]),
  .inr (9,0,![4,2,0,3,1]),
  .inr (9,0,![2,0,3,1,4]),
  .inr (5,0,![0,3,1,4,2]),
  .inr (5,0,![3,0,4,2,1]),
  .inr (6,0,![3,0,4,2,1]),
  .inr (6,0,![0,3,2,1,4]),
  .inr (5,0,![3,0,2,1,4]),
  .inr (6,0,![0,3,1,4,2]),
  .inr (5,0,![0,3,2,1,4]),
  .inr (6,0,![3,0,2,1,4]),
  .inr (5,0,![3,0,1,4,2]),
  .inr (6,0,![3,0,1,4,2]),
  .inr (6,0,![0,3,4,2,1]),
  .inr (5,0,![0,3,4,2,1]),
  .inr (7,0,![1,4,0,3,2]),
  .inr (9,0,![0,3,2,1,4]),
  .inr (7,0,![0,3,2,1,4]),
  .inr (9,0,![1,4,0,3,2]),
  .inr (10,0,![0,3,2,1,4]),
  .inr (9,0,![2,1,4,0,3]),
  .inr (9,0,![4,0,3,2,1]),
  .inr (7,0,![2,1,4,0,3]),
  .inr (8,0,![0,3,2,1,4]),
  .inr (7,0,![4,0,3,2,1]),
  .inr (11,0,![0,3,2,1,4]),
  .inr (7,0,![3,2,1,4,0]),
  .inr (9,0,![3,2,1,4,0]),
  .inr (3,0,![0,1,3,2,4]),
  .inr (4,0,![0,1,3,2,4]),
  .inr (7,0,![3,2,4,1,0]),
  .inr (8,0,![0,3,2,4,1]),
  .inr (7,0,![1,0,3,2,4]),
  .inr (9,0,![3,2,4,1,0]),
  .inr (9,0,![0,3,2,4,1]),
  .inr (7,0,![0,3,2,4,1]),
  .inr (7,0,![4,1,0,3,2]),
  .inr (10,0,![0,3,2,4,1]),
  .inr (9,0,![2,4,1,0,3]),
  .inr (9,0,![4,1,0,3,2]),
  .inr (11,0,![0,3,2,4,1]),
  .inr (9,0,![1,0,3,2,4]),
  .inr (7,0,![2,4,1,0,3]),
  .inr (5,0,![1,4,2,0,3]),
  .inr (5,0,![4,1,0,3,2]),
  .inr (6,0,![4,1,0,3,2]),
  .inr (6,0,![4,1,2,0,3]),
  .inr (6,0,![1,4,3,2,0]),
  .inr (5,0,![4,1,3,2,0]),
  .inr (6,0,![1,4,0,3,2]),
  .inr (5,0,![1,4,0,3,2]),
  .inr (6,0,![4,1,3,2,0]),
  .inr (6,0,![1,4,2,0,3]),
  .inr (5,0,![4,1,2,0,3]),
  .inr (5,0,![1,4,3,2,0]),
  .inr (2,0,![2,0,3,1,4]),
  .inr (1,0,![2,0,3,1,4]),
  .inr (2,0,![2,0,3,4,1]),
  .inr (1,0,![2,0,3,4,1]),
  .inr (3,0,![2,0,3,1,4]),
  .inr (4,0,![2,0,3,1,4]),
  .inr (1,0,![2,0,1,3,4]),
  .inr (2,0,![2,0,1,3,4]),
  .inr (2,0,![2,0,1,4,3]),
  .inr (1,0,![2,0,1,4,3]),
  .inr (5,0,![3,4,0,1,2]),
  .inr (6,0,![4,3,0,1,2]),
  .inr (6,0,![3,4,1,2,0]),
  .inr (6,0,![4,3,2,0,1]),
  .inr (5,0,![3,4,2,0,1]),
  .inr (5,0,![4,3,1,2,0]),
  .inr (6,0,![3,4,0,1,2]),
  .inr (5,0,![4,3,0,1,2]),
  .inr (5,0,![3,4,1,2,0]),
  .inr (5,0,![4,3,2,0,1]),
  .inr (6,0,![3,4,2,0,1]),
  .inr (6,0,![4,3,1,2,0]),
  .inr (7,0,![4,3,0,1,2]),
  .inr (7,0,![0,1,2,4,3]),
  .inr (9,0,![0,1,2,4,3]),
  .inr (11,0,![0,1,2,4,3]),
  .inr (7,0,![3,0,1,2,4]),
  .inr (7,0,![1,2,4,3,0]),
  .inr (9,0,![1,2,4,3,0]),
  .inr (8,0,![0,1,2,4,3]),
  .inr (7,0,![2,4,3,0,1]),
  .inr (9,0,![3,0,1,2,4]),
  .inr (9,0,![4,3,0,1,2]),
  .inr (9,0,![2,4,3,0,1]),
  .inr (10,0,![0,1,2,4,3]),
  .inr (3,0,![3,0,1,2,4]),
  .inr (4,0,![3,0,1,2,4]),
  .inr (1,0,![0,1,2,3,4]),
  .inr (2,0,![0,1,2,3,4]),
  .inr (2,0,![0,1,2,4,3]),
  .inr (1,0,![0,1,2,4,3]),
  .inr (6,0,![4,3,1,0,2]),
  .inr (5,0,![3,4,1,0,2]),
  .inr (6,0,![3,4,0,2,1]),
  .inr (5,0,![4,3,0,2,1]),
  .inr (5,0,![4,3,2,1,0]),
  .inr (6,0,![3,4,2,1,0]),
  .inr (5,0,![4,3,1,0,2]),
  .inr (6,0,![3,4,1,0,2]),
  .inr (5,0,![3,4,0,2,1]),
  .inr (6,0,![4,3,0,2,1]),
  .inr (6,0,![4,3,2,1,0]),
  .inr (5,0,![3,4,2,1,0]),
  .inr (1,0,![1,0,2,3,4]),
  .inr (2,0,![1,0,2,3,4]),
  .inr (2,0,![1,0,2,4,3]),
  .inr (1,0,![1,0,2,4,3]),
  .inr (4,0,![1,0,2,4,3]),
  .inr (3,0,![1,0,2,4,3]),
  .inr (0,0,![1,3,0,2,4]),
  .inr (4,0,![0,1,2,4,3]),
  .inr (3,0,![0,1,2,4,3]),
  .inr (7,0,![1,0,2,4,3]),
  .inr (9,0,![1,0,2,4,3]),
  .inr (7,0,![4,3,1,0,2]),
  .inr (11,0,![0,2,4,3,1]),
  .inr (9,0,![3,1,0,2,4]),
  .inr (10,0,![0,2,4,3,1]),
  .inr (9,0,![4,3,1,0,2]),
  .inr (8,0,![0,2,4,3,1]),
  .inr (7,0,![2,4,3,1,0]),
  .inr (9,0,![2,4,3,1,0]),
  .inr (7,0,![3,1,0,2,4]),
  .inr (9,0,![0,2,4,3,1]),
  .inr (7,0,![0,2,4,3,1]),
  .inr (5,0,![2,0,3,1,4]),
  .inr (6,0,![0,2,3,1,4]),
  .inr (6,0,![2,0,4,3,1]),
  .inr (6,0,![2,0,3,1,4]),
  .inr (6,0,![0,2,1,4,3]),
  .inr (5,0,![0,2,1,4,3]),
  .inr (5,0,![0,2,3,1,4]),
  .inr (5,0,![2,0,4,3,1]),
  .inr (5,0,![0,2,4,3,1]),
  .inr (5,0,![2,0,1,4,3]),
  .inr (6,0,![2,0,1,4,3]),
  .inr (6,0,![0,2,4,3,1]),
  .inr (7,0,![4,3,0,2,1]),
  .inr (11,0,![0,2,1,4,3]),
  .inr (7,0,![2,1,4,3,0]),
  .inr (9,0,![0,2,1,4,3]),
  .inr (7,0,![0,2,1,4,3]),
  .inr (8,0,![0,2,1,4,3]),
  .inr (9,0,![2,1,4,3,0]),
  .inr (7,0,![3,0,2,1,4]),
  .inr (9,0,![4,3,0,2,1]),
  .inr (10,0,![0,2,1,4,3]),
  .inr (9,0,![1,4,3,0,2]),
  .inr (9,0,![3,0,2,1,4]),
  .inr (7,0,![1,4,3,0,2]),
  .inr (4,0,![3,0,2,1,4]),
  .inr (3,0,![3,0,2,1,4]),
  .inr (0,0,![0,3,1,2,4]),
  .inr (3,0,![3,0,2,4,1]),
  .inr (4,0,![3,0,2,4,1]),
  .inr (2,0,![3,0,2,1,4]),
  .inr (1,0,![3,0,2,4,1]),
  .inr (1,0,![3,0,2,1,4]),
  .inr (2,0,![3,0,2,4,1]),
  .inr (6,0,![4,1,0,2,3]),
  .inr (5,0,![4,1,0,2,3]),
  .inr (5,0,![4,1,2,3,0]),
  .inr (5,0,![1,4,3,0,2]),
  .inr (5,0,![1,4,0,2,3]),
  .inr (6,0,![1,4,0,2,3]),
  .inr (6,0,![1,4,2,3,0]),
  .inr (6,0,![4,1,3,0,2]),
  .inr (5,0,![4,1,3,0,2]),
  .inr (5,0,![1,4,2,3,0]),
  .inr (6,0,![4,1,2,3,0]),
  .inr (6,0,![1,4,3,0,2]),
  .inr (7,0,![0,2,3,1,4]),
  .inr (9,0,![0,2,3,1,4]),
  .inr (7,0,![3,1,4,0,2]),
  .inr (9,0,![4,0,2,3,1]),
  .inr (8,0,![0,2,3,1,4]),
  .inr (7,0,![1,4,0,2,3]),
  .inr (9,0,![3,1,4,0,2]),
  .inr (10,0,![0,2,3,1,4]),
  .inr (9,0,![1,4,0,2,3]),
  .inr (7,0,![2,3,1,4,0]),
  .inr (9,0,![2,3,1,4,0]),
  .inr (7,0,![4,0,2,3,1]),
  .inr (11,0,![0,2,3,1,4]),
  .inr (0,0,![0,1,2,4,3]),
  .inr (5,0,![1,0,3,2,4]),
  .inr (6,0,![1,0,3,2,4]),
  .inr (6,0,![0,1,3,2,4]),
  .inr (5,0,![0,1,3,2,4]),
  .inr (5,0,![1,0,4,3,2]),
  .inr (6,0,![1,0,4,3,2]),
  .inr (6,0,![0,1,2,4,3]),
  .inr (5,0,![0,1,2,4,3]),
  .inr (5,0,![1,0,2,4,3]),
  .inr (6,0,![1,0,2,4,3]),
  .inr (6,0,![0,1,4,3,2]),
  .inr (5,0,![0,1,4,3,2]),
  .inr (7,0,![2,0,1,4,3]),
  .inr (11,0,![0,1,4,3,2]),
  .inr (7,0,![1,4,3,2,0]),
  .inr (9,0,![1,4,3,2,0]),
  .inr (9,0,![2,0,1,4,3]),
  .inr (9,0,![3,2,0,1,4]),
  .inr (10,0,![0,1,4,3,2]),
  .inr (7,0,![4,3,2,0,1]),
  .inr (9,0,![4,3,2,0,1]),
  .inr (7,0,![3,2,0,1,4]),
  .inr (9,0,![0,1,4,3,2]),
  .inr (7,0,![0,1,4,3,2]),
  .inr (8,0,![0,1,4,3,2]),
  .inr (4,0,![2,0,1,4,3]),
  .inr (3,0,![2,0,1,4,3]),
  .inr (0,0,![2,3,0,1,4]),
  .inr (4,0,![0,1,4,3,2]),
  .inr (3,0,![0,1,4,3,2]),
  .inr (11,0,![0,4,3,2,1]),
  .inr (9,0,![2,1,0,4,3]),
  .inr (10,0,![0,4,3,2,1]),
  .inr (9,0,![3,2,1,0,4]),
  .inr (7,0,![2,1,0,4,3]),
  .inr (9,0,![0,4,3,2,1]),
  .inr (7,0,![0,4,3,2,1]),
  .inr (7,0,![4,3,2,1,0]),
  .inr (9,0,![4,3,2,1,0]),
  .inr (8,0,![0,4,3,2,1]),
  .inr (9,0,![1,0,4,3,2]),
  .inr (7,0,![3,2,1,0,4]),
  .inr (7,0,![1,0,4,3,2]),
  .inr (4,0,![1,0,4,3,2]),
  .inr (3,0,![1,0,4,3,2]),
  .inr (0,0,![1,2,0,4,3]),
  .inr (0,0,![0,2,1,4,3]),
  .inr (4,0,![2,0,4,3,1]),
  .inr (3,0,![2,0,4,3,1]),
  .inr (11,0,![0,4,3,1,2]),
  .inr (7,0,![4,3,1,2,0]),
  .inr (7,0,![2,0,4,3,1]),
  .inr (9,0,![1,2,0,4,3]),
  .inr (9,0,![2,0,4,3,1]),
  .inr (7,0,![3,1,2,0,4]),
  .inr (7,0,![1,2,0,4,3]),
  .inr (9,0,![0,4,3,1,2]),
  .inr (7,0,![0,4,3,1,2]),
  .inr (8,0,![0,4,3,1,2]),
  .inr (9,0,![4,3,1,2,0]),
  .inr (10,0,![0,4,3,1,2]),
  .inr (9,0,![3,1,2,0,4]),
  .inr (5,0,![2,1,3,0,4]),
  .inr (6,0,![1,2,3,0,4]),
  .inr (6,0,![2,1,4,3,0]),
  .inr (6,0,![2,1,3,0,4]),
  .inr (5,0,![1,2,3,0,4]),
  .inr (5,0,![2,1,4,3,0]),
  .inr (6,0,![1,2,0,4,3]),
  .inr (5,0,![2,1,0,4,3]),
  .inr (5,0,![1,2,0,4,3]),
  .inr (6,0,![2,1,0,4,3]),
  .inr (5,0,![1,2,4,3,0]),
  .inr (6,0,![1,2,4,3,0]),
  .inr (2,0,![3,0,4,2,1]),
  .inr (1,0,![3,0,4,2,1]),
  .inr (1,0,![3,0,4,1,2]),
  .inr (2,0,![3,0,4,1,2]),
  .inr (0,0,![2,3,0,4,1]),
  .inr (4,0,![3,0,4,1,2]),
  .inr (3,0,![3,0,4,1,2]),
  .inr (7,0,![1,2,3,0,4]),
  .inr (9,0,![1,2,3,0,4]),
  .inr (8,0,![0,4,1,2,3]),
  .inr (7,0,![0,4,1,2,3]),
  .inr (7,0,![3,0,4,1,2]),
  .inr (9,0,![4,1,2,3,0]),
  .inr (7,0,![4,1,2,3,0]),
  .inr (11,0,![0,4,1,2,3]),
  .inr (9,0,![3,0,4,1,2]),
  .inr (10,0,![0,4,1,2,3]),
  .inr (9,0,![2,3,0,4,1]),
  .inr (9,0,![0,4,1,2,3]),
  .inr (7,0,![2,3,0,4,1]),
  .inr (6,0,![4,0,1,2,3]),
  .inr (5,0,![4,0,1,2,3]),
  .inr (5,0,![0,4,1,2,3]),
  .inr (6,0,![0,4,1,2,3]),
  .inr (5,0,![4,0,2,3,1]),
  .inr (6,0,![4,0,2,3,1]),
  .inr (5,0,![0,4,3,1,2]),
  .inr (6,0,![0,4,3,1,2]),
  .inr (6,0,![0,4,2,3,1]),
  .inr (5,0,![0,4,2,3,1]),
  .inr (6,0,![4,0,3,1,2]),
  .inr (5,0,![4,0,3,1,2]),
  .inr (2,0,![3,0,1,2,4]),
  .inr (1,0,![3,0,1,2,4]),
  .inr (1,0,![3,0,1,4,2]),
  .inr (2,0,![3,0,1,4,2]),
  .inr (4,0,![3,0,1,4,2]),
  .inr (3,0,![3,0,1,4,2]),
  .inr (10,0,![0,1,4,2,3]),
  .inr (9,0,![2,3,0,1,4]),
  .inr (9,0,![3,0,1,4,2]),
  .inr (9,0,![1,4,2,3,0]),
  .inr (7,0,![1,4,2,3,0]),
  .inr (7,0,![3,0,1,4,2]),
  .inr (11,0,![0,1,4,2,3]),
  .inr (9,0,![4,2,3,0,1]),
  .inr (7,0,![4,2,3,0,1]),
  .inr (7,0,![0,1,4,2,3]),
  .inr (8,0,![0,1,4,2,3]),
  .inr (9,0,![0,1,4,2,3]),
  .inr (7,0,![2,3,0,1,4]),
  .inr (6,0,![3,2,4,0,1]),
  .inr (5,0,![2,3,4,0,1]),
  .inr (5,0,![3,2,4,0,1]),
  .inr (6,0,![2,3,4,0,1]),
  .inr (5,0,![2,3,1,4,0]),
  .inr (6,0,![3,2,1,4,0]),
  .inr (6,0,![2,3,1,4,0]),
  .inr (5,0,![3,2,1,4,0]),
  .inr (5,0,![2,3,0,1,4]),
  .inr (6,0,![3,2,0,1,4]),
  .inr (6,0,![2,3,0,1,4]),
  .inr (5,0,![3,2,0,1,4]),
  .inr (0,0,![0,3,1,4,2]),
  .inr (4,0,![3,0,4,2,1]),
  .inr (3,0,![3,0,4,2,1]),
  .inr (0,0,![1,3,0,4,2]),
  .inr (4,0,![1,0,4,2,3]),
  .inr (3,0,![1,0,4,2,3]),
  .inr (2,0,![1,0,4,3,2]),
  .inr (1,0,![1,0,4,3,2]),
  .inr (1,0,![1,0,4,2,3]),
  .inr (2,0,![1,0,4,2,3]),
  .inr (4,0,![0,1,4,2,3]),
  .inr (3,0,![0,1,4,2,3]),
  .inr (7,0,![0,4,2,3,1]),
  .inr (9,0,![0,4,2,3,1]),
  .inr (7,0,![3,1,0,4,2]),
  .inr (9,0,![2,3,1,0,4]),
  .inr (10,0,![0,4,2,3,1]),
  .inr (9,0,![3,1,0,4,2]),
  .inr (11,0,![0,4,2,3,1]),
  .inr (7,0,![2,3,1,0,4]),
  .inr (9,0,![1,0,4,2,3]),
  .inr (9,0,![4,2,3,1,0]),
  .inr (7,0,![4,2,3,1,0]),
  .inr (8,0,![0,4,2,3,1]),
  .inr (7,0,![1,0,4,2,3]),
  .inr (5,0,![3,1,4,2,0]),
  .inr (5,0,![1,3,0,4,2]),
  .inr (6,0,![3,1,4,2,0]),
  .inr (6,0,![1,3,2,0,4]),
  .inr (5,0,![1,3,4,2,0]),
  .inr (5,0,![3,1,2,0,4]),
  .inr (5,0,![1,3,2,0,4]),
  .inr (6,0,![1,3,0,4,2]),
  .inr (5,0,![3,1,0,4,2]),
  .inr (6,0,![3,1,0,4,2]),
  .inr (6,0,![3,1,2,0,4]),
  .inr (6,0,![1,3,4,2,0]),
  .inr (7,0,![2,1,3,0,4]),
  .inr (8,0,![0,4,2,1,3]),
  .inr (7,0,![3,0,4,2,1]),
  .inr (11,0,![0,4,2,1,3]),
  .inr (7,0,![4,2,1,3,0]),
  .inr (9,0,![4,2,1,3,0]),
  .inr (9,0,![3,0,4,2,1]),
  .inr (7,0,![1,3,0,4,2]),
  .inr (9,0,![0,4,2,1,3]),
  .inr (7,0,![0,4,2,1,3]),
  .inr (9,0,![1,3,0,4,2]),
  .inr (10,0,![0,4,2,1,3]),
  .inr (9,0,![2,1,3,0,4]),
  .inr (5,0,![0,4,2,1,3]),
  .inr (5,0,![4,0,1,3,2]),
  .inr (6,0,![4,0,1,3,2]),
  .inr (6,0,![4,0,2,1,3]),
  .inr (6,0,![0,4,3,2,1]),
  .inr (5,0,![0,4,3,2,1]),
  .inr (6,0,![0,4,1,3,2]),
  .inr (5,0,![0,4,1,3,2]),
  .inr (5,0,![4,0,3,2,1]),
  .inr (6,0,![4,0,3,2,1]),
  .inr (6,0,![0,4,2,1,3]),
  .inr (5,0,![4,0,2,1,3]),
  .inr (2,0,![0,1,4,3,2]),
  .inr (1,0,![0,1,4,3,2]),
  .inr (1,0,![0,1,4,2,3]),
  .inr (2,0,![0,1,4,2,3]),
  .inr (5,0,![3,2,4,1,0]),
  .inr (6,0,![2,3,4,1,0]),
  .inr (6,0,![3,2,4,1,0]),
  .inr (5,0,![2,3,4,1,0]),
  .inr (5,0,![2,3,0,4,1]),
  .inr (6,0,![3,2,0,4,1]),
  .inr (5,0,![3,2,1,0,4]),
  .inr (6,0,![2,3,1,0,4]),
  .inr (6,0,![2,3,0,4,1]),
  .inr (5,0,![3,2,0,4,1]),
  .inr (6,0,![3,2,1,0,4]),
  .inr (5,0,![2,3,1,0,4]),
  .inr (7,0,![0,4,1,3,2]),
  .inr (9,0,![1,3,2,0,4]),
  .inr (7,0,![1,3,2,0,4]),
  .inr (9,0,![0,4,1,3,2]),
  .inr (10,0,![0,4,1,3,2]),
  .inr (9,0,![2,0,4,1,3]),
  .inr (9,0,![3,2,0,4,1]),
  .inr (8,0,![0,4,1,3,2]),
  .inr (9,0,![4,1,3,2,0]),
  .inr (7,0,![2,0,4,1,3]),
  .inr (7,0,![4,1,3,2,0]),
  .inr (11,0,![0,4,1,3,2]),
  .inr (7,0,![3,2,0,4,1]),
  .inr (4,0,![2,0,4,1,3]),
  .inr (3,0,![2,0,4,1,3]),
  .inr (2,0,![2,0,4,3,1]),
  .inr (1,0,![2,0,4,3,1]),
  .inr (1,0,![2,0,4,1,3]),
  .inr (2,0,![2,0,4,1,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb000valid : sweep orb000 reps1 (extensions orb000 pool) orb000data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb000step : advance orb000 reps1 :=
  step pool_mem (by simp [orb000]) (by decide +kernel) orb000valid

end ThreeTail.Orb

namespace ThreeTail.Orb

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb100 : Block := [anchor,(![0,1,3,4,2],![0,1,4,2,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb100data : List Witness := [
  .inr (3,0,![0,1,2,3,4]),
  .inr (3,1,![0,1,4,3,2]),
  .inr (3,0,![1,0,2,3,4]),
  .inr (8,0,![0,1,2,3,4]),
  .inr (8,1,![1,0,2,4,3]),
  .inr (3,1,![1,0,4,3,2]),
  .inr (10,0,![0,1,2,3,4]),
  .inr (9,0,![0,1,2,3,4]),
  .inr (11,0,![0,1,2,3,4]),
  .inr (10,1,![1,0,2,4,3]),
  .inr (12,0,![0,1,2,3,4]),
  .inr (13,0,![0,1,2,3,4]),
  .inr (5,1,![0,1,2,4,3]),
  .inr (4,1,![0,1,2,4,3]),
  .inr (3,0,![0,1,3,4,2]),
  .inr (0,1,![0,1,2,4,3]),
  .inr (5,1,![1,0,2,4,3]),
  .inr (4,1,![1,0,2,4,3]),
  .inr (0,1,![1,0,2,4,3]),
  .inr (3,0,![1,0,3,4,2]),
  .inr (8,0,![1,0,2,3,4]),
  .inr (8,1,![0,1,2,4,3]),
  .inr (12,0,![1,0,2,3,4]),
  .inr (13,0,![1,0,2,3,4]),
  .inr (10,0,![1,0,2,3,4]),
  .inr (9,0,![1,0,2,3,4]),
  .inr (11,0,![1,0,2,3,4]),
  .inr (10,1,![0,1,2,4,3]),
  .inr (3,1,![0,1,2,4,3]),
  .inr (5,0,![0,1,3,4,2]),
  .inr (4,0,![0,1,3,4,2]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (7,0,![0,1,3,4,2]),
  .inr (6,0,![0,1,3,4,2]),
  .inr (7,1,![0,1,2,4,3]),
  .inr (6,1,![0,1,2,4,3]),
  .inr (3,1,![1,0,2,4,3]),
  .inr (0,0,![1,0,3,4,2]),
  .inr (0,0,![0,1,3,4,2]),
  .inr (5,0,![1,0,3,4,2]),
  .inr (4,0,![1,0,3,4,2]),
  .inr (8,1,![1,0,3,2,4]),
  .inr (10,1,![1,0,3,2,4]),
  .inr (11,0,![0,1,3,4,2]),
  .inr (9,0,![0,1,3,4,2]),
  .inr (10,0,![0,1,3,4,2]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (7,0,![1,0,3,4,2]),
  .inr (6,0,![1,0,3,4,2]),
  .inr (7,1,![1,0,2,4,3]),
  .inr (6,1,![1,0,2,4,3]),
  .inr (13,0,![0,1,3,4,2]),
  .inr (12,0,![0,1,3,4,2]),
  .inr (8,0,![0,1,3,4,2]),
  .inr (4,0,![0,1,2,3,4]),
  .inr (5,0,![0,1,2,3,4]),
  .inr (6,0,![0,1,2,3,4]),
  .inr (6,1,![0,1,4,3,2]),
  .inr (7,1,![0,1,4,3,2]),
  .inr (7,0,![0,1,2,3,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,0,-1),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inr (4,1,![0,1,4,3,2]),
  .inr (5,1,![0,1,4,3,2]),
  .inr (0,0,![0,1,2,3,4]),
  .inr (5,0,![1,0,2,3,4]),
  .inr (4,0,![1,0,2,3,4]),
  .inr (0,0,![1,0,2,3,4]),
  .inr (0,1,![1,0,4,3,2]),
  .inr (6,0,![1,0,2,3,4]),
  .inr (6,1,![1,0,4,3,2]),
  .inr (7,0,![1,0,2,3,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,0,-1),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inr (7,1,![1,0,4,3,2]),
  .inr (12,0,![1,0,4,2,3]),
  .inr (13,0,![1,0,4,2,3]),
  .inr (9,0,![1,0,4,2,3]),
  .inr (10,1,![0,1,4,3,2]),
  .inr (10,0,![1,0,4,2,3]),
  .inr (11,0,![1,0,4,2,3]),
  .inr (0,1,![0,1,4,3,2]),
  .inr (4,1,![1,0,4,3,2]),
  .inr (5,1,![1,0,4,3,2]),
  .inr (8,0,![1,0,4,2,3]),
  .inr (8,1,![0,1,4,3,2]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (2,0,![0,1,2,3,4]),
  .inr (1,0,![0,1,2,3,4]),
  .inr (1,0,![1,0,2,3,4]),
  .inr (2,0,![1,0,2,3,4]),
  .inr (2,0,![0,1,3,4,2]),
  .inr (1,0,![0,1,3,4,2]),
  .inr (1,0,![1,0,4,2,3]),
  .inr (2,0,![1,0,4,2,3]),
  .inr (2,0,![0,1,4,2,3]),
  .inr (1,0,![0,1,4,2,3]),
  .inr (1,0,![1,0,3,4,2]),
  .inr (2,0,![1,0,3,4,2]),
  .inr (7,1,![0,1,3,2,4]),
  .inr (6,1,![0,1,3,2,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,-1)]),
  .inr (6,0,![0,1,4,2,3]),
  .inr (7,0,![0,1,4,2,3]),
  .inr (5,1,![0,1,3,2,4]),
  .inr (4,1,![0,1,3,2,4]),
  .inr (3,0,![0,1,4,2,3]),
  .inr (6,1,![1,0,3,2,4]),
  .inr (7,1,![1,0,3,2,4]),
  .inl (0,2,3,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1),(2,3,-1)]),
  .inr (7,0,![1,0,4,2,3]),
  .inr (6,0,![1,0,4,2,3]),
  .inr (0,1,![1,0,3,2,4]),
  .inr (0,1,![0,1,3,2,4]),
  .inr (5,1,![1,0,3,2,4]),
  .inr (4,1,![1,0,3,2,4]),
  .inr (9,0,![0,1,4,2,3]),
  .inr (10,1,![1,0,4,3,2]),
  .inr (11,0,![0,1,4,2,3]),
  .inr (10,0,![0,1,4,2,3]),
  .inr (12,0,![0,1,4,2,3]),
  .inr (13,0,![0,1,4,2,3]),
  .inr (8,0,![0,1,4,2,3]),
  .inr (3,0,![1,0,4,2,3]),
  .inr (8,1,![1,0,4,3,2]),
  .inr (3,1,![0,1,3,2,4]),
  .inr (4,0,![0,1,4,2,3]),
  .inr (5,0,![0,1,4,2,3]),
  .inr (0,0,![1,0,4,2,3]),
  .inr (3,1,![1,0,3,2,4]),
  .inr (8,1,![0,1,3,2,4]),
  .inr (13,0,![1,0,3,4,2]),
  .inr (12,0,![1,0,3,4,2]),
  .inr (0,0,![0,1,4,2,3]),
  .inr (4,0,![1,0,4,2,3]),
  .inr (5,0,![1,0,4,2,3]),
  .inr (10,1,![0,1,3,2,4]),
  .inr (11,0,![1,0,3,4,2]),
  .inr (9,0,![1,0,3,4,2]),
  .inr (10,0,![1,0,3,4,2]),
  .inr (8,0,![1,0,3,4,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb100valid : sweep orb100 reps2 (extensions orb100 pool) orb100data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb100step : advance orb100 reps2 :=
  step pool_mem (by simp [orb100]) (by decide +kernel) orb100valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb101 : Block := [anchor,(![0,2,1,4,3],![0,3,4,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb101data : List Witness := [
  .inr (0,0,![0,4,3,1,2]),
  .inr (14,0,![4,3,1,2,0]),
  .inr (14,1,![3,4,2,1,0]),
  .inr (15,0,![0,2,1,4,3]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inr (14,0,![0,1,2,3,4]),
  .inr (0,0,![0,2,1,3,4]),
  .inr (14,1,![0,4,3,2,1]),
  .inr (14,1,![0,2,1,4,3]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,3,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inr (15,0,![0,1,2,3,4]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inr (14,0,![1,2,4,3,0]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,1,[(1,1,1),(2,0,1),(2,3,1)]),
  .inr (15,0,![0,3,4,1,2]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inr (14,1,![2,1,3,4,0]),
  .inr (15,1,![0,4,3,2,1]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inr (14,0,![0,3,4,1,2]),
  .inr (14,1,![0,1,2,3,4]),
  .inr (14,0,![0,2,1,4,3]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inr (15,1,![0,1,2,3,4]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inr (0,0,![0,1,2,4,3]),
  .inr (14,1,![4,3,1,2,0]),
  .inr (14,1,![1,2,4,3,0]),
  .inr (14,0,![3,4,2,1,0]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,1,1),(2,2,1)]),
  .inr (15,1,![0,2,1,4,3]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,2,[(1,1,1),(1,2,-1),(2,0,2),(2,2,1),(2,3,1)]),
  .inr (0,0,![0,3,4,2,1]),
  .inr (14,0,![0,4,3,2,1]),
  .inr (15,0,![0,4,3,2,1]),
  .inl (0,1,3,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inl (0,1,2,2,[(1,1,1),(1,2,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,1,1,[(1,2,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inr (14,1,![0,3,4,1,2]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,1,1),(2,3,1)]),
  .inl (0,0,2,1,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,3,1)]),
  .inl (0,1,2,2,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inl (0,1,3,2,[(1,1,1),(1,3,-1),(2,0,1),(2,1,1),(2,2,1)]),
  .inr (15,1,![0,3,4,1,2]),
  .inr (14,0,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb101valid : sweep orb101 reps2 (extensions orb101 pool) orb101data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb101step : advance orb101 reps2 :=
  step pool_mem (by simp [orb101]) (by decide +kernel) orb101valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb102 : Block := [anchor,(![0,2,1,4,3],![0,3,4,2,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb102data : List Witness := [
  .inr (20,0,![0,1,2,3,4]),
  .inr (20,1,![0,1,2,4,3]),
  .inr (19,0,![0,2,1,4,3]),
  .inr (8,1,![2,3,1,4,0]),
  .inr (16,1,![0,1,2,4,3]),
  .inr (18,0,![0,2,1,4,3]),
  .inr (17,0,![0,2,1,4,3]),
  .inl (0,0,4,3,[(1,1,1),(1,2,3),(1,3,2),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (23,0,![0,2,1,4,3]),
  .inr (22,0,![0,2,1,4,3]),
  .inr (23,1,![0,1,2,4,3]),
  .inl (0,0,4,3,[(1,1,-1),(1,3,1),(2,0,3),(2,1,1),(2,2,2)]),
  .inr (22,1,![0,1,2,4,3]),
  .inr (21,1,![0,1,2,4,3]),
  .inr (21,0,![0,2,1,4,3]),
  .inr (16,0,![0,1,2,3,4]),
  .inr (18,1,![0,2,1,3,4]),
  .inr (17,1,![0,2,1,3,4]),
  .inr (8,0,![2,4,1,3,0]),
  .inr (8,0,![4,1,3,2,0]),
  .inr (20,1,![0,4,3,2,1]),
  .inr (8,1,![3,1,4,2,0]),
  .inr (18,0,![0,3,4,2,1]),
  .inr (17,0,![0,3,4,2,1]),
  .inr (16,1,![0,4,3,2,1]),
  .inr (19,1,![0,2,1,3,4]),
  .inr (21,1,![0,2,1,3,4]),
  .inr (21,0,![0,1,2,3,4]),
  .inr (23,1,![0,2,1,3,4]),
  .inr (22,1,![0,2,1,3,4]),
  .inl (0,0,3,3,[(1,1,-1),(1,2,-2),(1,3,-1),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (22,0,![0,1,2,3,4]),
  .inr (23,0,![0,1,2,3,4]),
  .inl (0,0,3,3,[(1,1,1),(1,2,-1),(1,3,-2),(2,0,3),(2,1,1),(2,2,2)]),
  .inr (20,0,![0,3,4,2,1]),
  .inr (16,0,![0,3,4,2,1]),
  .inr (17,1,![0,4,3,2,1]),
  .inr (18,1,![0,4,3,2,1]),
  .inr (19,1,![0,4,3,2,1]),
  .inl (0,1,2,5,[(1,1,2),(1,2,-1),(1,3,1),(2,1,2),(2,2,-1),(2,3,1)]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,2,3,[(1,1,2),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(2,2,-1),(2,3,1)]),
  .inr (23,1,![0,4,3,2,1]),
  .inr (22,1,![0,4,3,2,1]),
  .inl (0,0,2,3,[(1,1,1),(1,2,-1),(1,3,2),(2,0,1),(2,1,-2),(2,2,-2),(2,3,-1)]),
  .inr (22,0,![0,3,4,2,1]),
  .inr (23,0,![0,3,4,2,1]),
  .inr (21,1,![0,4,3,2,1]),
  .inr (21,0,![0,3,4,2,1]),
  .inr (19,0,![0,3,4,2,1]),
  .inr (8,1,![1,4,2,3,0]),
  .inr (8,0,![1,3,2,4,0]),
  .inr (19,1,![0,1,2,4,3]),
  .inr (20,0,![0,2,1,4,3]),
  .inr (17,1,![0,1,2,4,3]),
  .inr (18,1,![0,1,2,4,3]),
  .inr (16,0,![0,2,1,4,3]),
  .inr (18,0,![0,1,2,3,4]),
  .inr (17,0,![0,1,2,3,4]),
  .inr (16,1,![0,2,1,3,4]),
  .inr (20,1,![0,2,1,3,4]),
  .inr (8,1,![4,2,3,1,0]),
  .inr (20,0,![0,4,3,1,2]),
  .inr (8,0,![3,2,4,1,0]),
  .inr (19,1,![0,3,4,1,2]),
  .inr (19,0,![0,1,2,3,4]),
  .inr (20,1,![0,3,4,1,2]),
  .inr (19,0,![0,4,3,1,2]),
  .inr (16,1,![0,3,4,1,2]),
  .inr (17,0,![0,4,3,1,2]),
  .inr (18,0,![0,4,3,1,2]),
  .inr (21,0,![0,4,3,1,2]),
  .inr (21,1,![0,3,4,1,2]),
  .inr (23,1,![0,3,4,1,2]),
  .inr (22,0,![0,4,3,1,2]),
  .inl (0,0,1,3,[(1,2,1),(1,3,-1),(2,0,1),(2,1,-2),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-1),(2,2,-1),(2,3,1)]),
  .inr (23,0,![0,4,3,1,2]),
  .inr (22,1,![0,3,4,1,2]),
  .inr (18,1,![0,3,4,1,2]),
  .inr (17,1,![0,3,4,1,2]),
  .inr (16,0,![0,4,3,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb102valid : sweep orb102 reps2 (extensions orb102 pool) orb102data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb102step : advance orb102 reps2 :=
  step pool_mem (by simp [orb102]) (by decide +kernel) orb102valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb103 : Block := [anchor,(![0,2,3,4,1],![0,3,4,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb103data : List Witness := [
  .inr (4,2,![3,4,2,0,1]),
  .inr (17,2,![4,3,1,2,0]),
  .inr (29,0,![0,2,3,4,1]),
  .inr (29,1,![0,1,4,3,2]),
  .inr (4,2,![4,3,1,0,2]),
  .inr (26,0,![0,2,3,4,1]),
  .inr (28,0,![0,2,3,4,1]),
  .inr (27,0,![0,2,3,4,1]),
  .inr (25,1,![0,4,3,2,1]),
  .inr (20,1,![3,2,1,4,0]),
  .inr (26,1,![0,2,1,4,3]),
  .inr (4,2,![4,1,3,0,2]),
  .inr (20,1,![1,4,3,2,0]),
  .inr (20,0,![4,1,2,3,0]),
  .inr (4,2,![1,4,2,0,3]),
  .inr (26,0,![0,3,4,1,2]),
  .inr (4,2,![3,2,4,0,1]),
  .inr (26,0,![0,1,2,3,4]),
  .inr (27,0,![0,1,2,3,4]),
  .inr (28,0,![0,1,2,3,4]),
  .inl (0,0,4,3,[(1,1,1),(1,2,2),(1,3,3),(2,0,3),(2,1,2),(2,3,1)]),
  .inr (24,1,![0,4,3,2,1]),
  .inr (25,0,![0,3,4,1,2]),
  .inr (17,2,![1,4,2,3,0]),
  .inr (29,0,![0,3,4,1,2]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,1),(2,1,3),(2,2,-1),(2,3,1)]),
  .inr (27,0,![0,3,4,1,2]),
  .inr (28,0,![0,3,4,1,2]),
  .inl (0,0,2,3,[(1,1,1),(1,2,-2),(1,3,-1),(2,0,3),(2,1,1),(2,3,2)]),
  .inr (24,1,![0,2,1,4,3]),
  .inr (24,0,![0,3,4,1,2]),
  .inl (0,0,3,3,[(1,1,2),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inr (27,1,![0,2,1,4,3]),
  .inr (28,1,![0,2,1,4,3]),
  .inr (29,1,![0,2,1,4,3]),
  .inr (17,2,![4,1,3,2,0]),
  .inr (25,1,![0,2,1,4,3]),
  .inr (20,0,![2,3,4,1,0]),
  .inr (25,0,![0,1,2,3,4]),
  .inr (17,2,![3,4,2,1,0]),
  .inr (25,1,![0,1,4,3,2]),
  .inr (24,1,![0,1,4,3,2]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(2,3,-1)]),
  .inl (0,0,2,3,[(1,1,-1),(1,2,-1),(1,3,-2),(2,0,3),(2,1,2),(2,3,1)]),
  .inr (24,0,![0,2,3,4,1]),
  .inr (27,1,![0,1,4,3,2]),
  .inr (28,1,![0,1,4,3,2]),
  .inr (26,1,![0,1,4,3,2]),
  .inr (20,1,![4,3,2,1,0]),
  .inr (20,0,![3,4,1,2,0]),
  .inr (25,0,![0,2,3,4,1]),
  .inr (24,0,![0,1,2,3,4]),
  .inl (0,0,1,3,[(1,2,-1),(1,3,1),(2,0,1),(2,1,-2),(2,2,-1),(2,3,-2)]),
  .inr (28,1,![0,4,3,2,1]),
  .inr (27,1,![0,4,3,2,1]),
  .inr (26,1,![0,4,3,2,1]),
  .inr (4,2,![2,3,1,0,4]),
  .inl (0,1,2,5,[(1,1,1),(1,2,-1),(1,3,-2),(2,1,2),(2,2,-2),(2,3,1)]),
  .inr (27,1,![0,3,2,1,4]),
  .inr (28,1,![0,3,2,1,4]),
  .inr (26,1,![0,3,2,1,4]),
  .inr (4,2,![1,2,4,0,3]),
  .inr (29,0,![0,4,1,2,3]),
  .inr (29,1,![0,3,2,1,4]),
  .inr (17,2,![1,2,4,3,0]),
  .inr (4,2,![2,1,3,0,4]),
  .inr (17,2,![3,2,4,1,0]),
  .inr (29,0,![0,1,2,3,4]),
  .inr (29,1,![0,4,3,2,1]),
  .inr (17,2,![2,3,1,4,0]),
  .inr (25,1,![0,3,2,1,4]),
  .inr (20,1,![2,1,4,3,0]),
  .inr (20,0,![1,2,3,4,0]),
  .inr (26,0,![0,4,1,2,3]),
  .inr (27,0,![0,4,1,2,3]),
  .inr (28,0,![0,4,1,2,3]),
  .inl (0,0,3,3,[(1,1,1),(1,2,2),(1,3,-1),(2,0,1),(2,1,-2),(2,2,-1),(2,3,-2)]),
  .inr (24,1,![0,3,2,1,4]),
  .inr (24,0,![0,4,1,2,3]),
  .inl (0,0,4,3,[(1,1,-1),(1,2,1),(2,0,3),(2,1,1),(2,3,2)]),
  .inr (25,0,![0,4,1,2,3]),
  .inr (17,2,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb103valid : sweep orb103 reps2 (extensions orb103 pool) orb103data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb103step : advance orb103 reps2 :=
  step pool_mem (by simp [orb103]) (by decide +kernel) orb103valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb104 : Block := [anchor,(![0,2,3,4,1],![0,4,1,2,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb104data : List Witness := [
  .inr (5,2,![3,4,2,0,1]),
  .inr (20,2,![2,0,1,3,4]),
  .inr (18,2,![4,3,1,2,0]),
  .inr (34,0,![0,2,3,4,1]),
  .inr (34,1,![0,1,4,3,2]),
  .inr (5,2,![4,3,1,0,2]),
  .inr (26,2,![4,2,1,0,3]),
  .inr (32,0,![0,2,3,4,1]),
  .inr (33,0,![0,2,3,4,1]),
  .inr (20,2,![4,0,1,3,2]),
  .inr (31,1,![0,4,3,2,1]),
  .inr (26,2,![4,2,3,0,1]),
  .inr (5,2,![4,1,3,0,2]),
  .inr (5,2,![1,4,2,0,3]),
  .inr (26,2,![1,3,2,0,4]),
  .inr (5,2,![3,2,4,0,1]),
  .inr (26,2,![3,1,4,0,2]),
  .inr (32,0,![0,1,2,3,4]),
  .inr (33,0,![0,1,2,3,4]),
  .inr (30,1,![0,4,3,2,1]),
  .inl (0,1,4,3,[(1,1,3),(1,2,1),(1,3,2),(2,2,1),(2,3,-1)]),
  .inr (31,0,![0,3,4,1,2]),
  .inr (20,2,![3,0,2,4,1]),
  .inr (18,2,![1,4,2,3,0]),
  .inr (34,0,![0,3,4,1,2]),
  .inl (0,1,2,5,[(1,1,2),(1,2,-2),(1,3,1),(2,1,1),(2,2,-1),(2,3,-2)]),
  .inr (33,0,![0,3,4,1,2]),
  .inr (32,0,![0,3,4,1,2]),
  .inr (30,1,![0,2,1,4,3]),
  .inl (0,1,4,3,[(1,1,2),(1,2,1),(1,3,1),(2,0,1),(2,1,2),(2,2,1),(2,3,1)]),
  .inl (0,1,4,3,[(1,1,2),(1,2,1),(1,3,1),(2,0,1),(2,1,2),(2,2,1),(2,3,1)]),
  .inr (30,0,![0,3,4,1,2]),
  .inr (33,1,![0,2,1,4,3]),
  .inr (32,1,![0,2,1,4,3]),
  .inr (34,1,![0,2,1,4,3]),
  .inr (18,2,![4,1,3,2,0]),
  .inr (20,2,![2,0,3,1,4]),
  .inr (31,1,![0,2,1,4,3]),
  .inr (31,0,![0,1,2,3,4]),
  .inr (20,2,![1,0,4,2,3]),
  .inr (18,2,![3,4,2,1,0]),
  .inr (20,2,![1,0,2,4,3]),
  .inr (31,1,![0,1,4,3,2]),
  .inr (30,1,![0,1,4,3,2]),
  .inl (0,1,2,3,[(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inl (0,1,2,3,[(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inr (30,0,![0,2,3,4,1]),
  .inr (33,1,![0,1,4,3,2]),
  .inr (32,1,![0,1,4,3,2]),
  .inr (26,2,![3,1,2,0,4]),
  .inr (31,0,![0,2,3,4,1]),
  .inl (0,1,4,3,[(1,1,3),(1,2,1),(1,3,2),(2,2,1),(2,3,-1)]),
  .inr (30,0,![0,1,2,3,4]),
  .inr (32,1,![0,4,3,2,1]),
  .inr (33,1,![0,4,3,2,1]),
  .inr (26,2,![2,4,1,0,3]),
  .inr (5,2,![2,3,1,0,4]),
  .inl (0,1,2,5,[(1,1,3),(1,2,-1),(1,3,1),(2,1,-1),(2,2,-3),(2,3,-2)]),
  .inr (33,1,![0,3,2,1,4]),
  .inr (32,1,![0,3,2,1,4]),
  .inr (26,2,![1,3,4,0,2]),
  .inr (5,2,![1,2,4,0,3]),
  .inr (34,0,![0,4,1,2,3]),
  .inr (34,1,![0,3,2,1,4]),
  .inr (18,2,![1,2,4,3,0]),
  .inr (20,2,![3,0,4,2,1]),
  .inr (5,2,![2,1,3,0,4]),
  .inr (18,2,![3,2,4,1,0]),
  .inr (34,0,![0,1,2,3,4]),
  .inr (34,1,![0,4,3,2,1]),
  .inr (18,2,![2,3,1,4,0]),
  .inr (31,1,![0,3,2,1,4]),
  .inr (26,2,![2,4,3,0,1]),
  .inr (32,0,![0,4,1,2,3]),
  .inr (33,0,![0,4,1,2,3]),
  .inr (30,1,![0,3,2,1,4]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inl (0,1,2,3,[(1,1,1),(1,2,-1),(2,1,1),(2,2,-1)]),
  .inr (30,0,![0,4,1,2,3]),
  .inr (31,0,![0,4,1,2,3]),
  .inr (20,2,![4,0,3,1,2]),
  .inr (18,2,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb104valid : sweep orb104 reps2 (extensions orb104 pool) orb104data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb104step : advance orb104 reps2 :=
  step pool_mem (by simp [orb104]) (by decide +kernel) orb104valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb105 : Block := [anchor,(![1,0,3,4,2],![2,3,4,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb105data : List Witness := [
  .inr (4,0,![3,4,2,0,1]),
  .inr (4,1,![3,2,4,1,0]),
  .inr (32,0,![4,2,1,3,0]),
  .inr (21,1,![3,2,1,4,0]),
  .inl (0,0,1,8,[(1,0,3),(1,1,-4),(1,2,-1),(1,3,-3),(2,0,2),(2,1,-1),(2,2,3),(2,3,1)]),
  .inl (0,0,1,7,[(1,0,2),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,1,-2),(2,2,2),(2,3,-1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inl (0,0,3,2,[(1,0,1),(1,1,1),(2,0,2),(2,1,1),(2,2,1)]),
  .inl (0,0,2,2,[(1,0,1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,2,[(1,1,-3),(1,2,-1),(1,3,-2),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,2,1),(2,3,1)]),
  .inr (13,1,![4,0,3,1,2]),
  .inr (18,0,![0,1,3,2,4]),
  .inr (24,0,![0,1,3,2,4]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-3),(1,2,-1),(1,3,-2),(2,1,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,2,[(1,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,1),(2,1,2),(2,2,2),(2,3,1)]),
  .inl (0,0,2,2,[(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,4,2,[(1,0,1),(1,2,2),(1,3,1),(2,0,2),(2,1,1),(2,3,1)]),
  .inr (2,0,![1,0,3,2,4]),
  .inr (2,1,![0,1,3,4,2]),
  .inr (24,1,![1,0,3,4,2]),
  .inr (13,0,![2,1,3,0,4]),
  .inr (18,1,![1,0,3,4,2]),
  .inl (0,0,1,4,[(1,0,-1),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,-1),(2,3,1)]),
  .inl (0,0,1,8,[(1,0,1),(1,1,-5),(1,2,-2),(1,3,-4),(2,0,4),(2,1,1),(2,2,3),(2,3,2)]),
  .inl (0,0,1,7,[(1,0,1),(1,1,-5),(1,2,-1),(1,3,-4),(2,0,4),(2,1,1),(2,2,2),(2,3,3)]),
  .inl (0,0,1,4,[(1,1,-3),(1,2,-1),(1,3,-2),(2,0,2),(2,1,1),(2,2,2),(2,3,1)]),
  .inr (21,0,![3,4,0,2,1]),
  .inr (32,1,![2,4,0,3,1]),
  .inr (27,1,![4,3,1,2,0]),
  .inl (0,0,1,8,[(1,0,1),(1,1,-4),(1,2,-1),(1,3,-3),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inl (0,0,1,8,[(1,0,2),(1,1,-5),(1,2,-1),(1,3,-3),(2,0,3),(2,1,-1),(2,2,2),(2,3,1)]),
  .inr (27,0,![2,3,0,4,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb105valid : sweep orb105 reps2 (extensions orb105 pool) orb105data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb105step : advance orb105 reps2 :=
  step pool_mem (by simp [orb105]) (by decide +kernel) orb105valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb106 : Block := [anchor,(![1,0,3,4,2],![2,3,4,1,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb106data : List Witness := [
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inr (28,0,![4,2,1,3,0]),
  .inr (33,1,![3,2,0,4,1]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-1)]),
  .inl (0,0,1,8,[(1,0,5),(1,1,-2),(1,2,3),(1,3,2),(2,0,1),(2,1,-4),(2,2,-2),(2,3,-3)]),
  .inl (0,0,1,7,[(1,0,2),(1,1,-3),(1,2,1),(1,3,-1),(2,0,2),(2,1,-3),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,1,-1),(2,3,-1)]),
  .inr (5,0,![4,2,3,1,0]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,2),(2,0,-1),(2,1,-1),(2,2,-2),(2,3,-2)]),
  .inl (0,0,2,2,[(1,0,1),(1,2,-1),(2,0,1),(2,1,1)]),
  .inr (30,1,![0,1,2,3,4]),
  .inr (21,2,![4,1,3,2,0]),
  .inl (0,0,1,8,[(1,0,2),(1,1,-1),(1,2,-2),(1,3,1),(2,0,5),(2,1,-1),(2,2,4),(2,3,2)]),
  .inl (0,1,2,1,[(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,3,1)]),
  .inr (17,1,![0,1,4,2,3]),
  .inr (17,0,![0,1,2,4,3]),
  .inr (12,1,![3,1,2,0,4]),
  .inl (0,0,3,3,[(1,0,1),(1,1,1),(1,2,2),(1,3,1),(2,0,1),(2,2,-1),(2,3,-2)]),
  .inr (12,0,![3,1,4,0,2]),
  .inl (0,0,3,3,[(1,0,2),(1,1,1),(1,2,1),(1,3,-1),(2,0,2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-1),(2,0,1),(2,2,1)]),
  .inl (0,0,1,7,[(1,0,5),(1,1,1),(1,2,2),(1,3,4),(2,0,1),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,3),(1,1,-1),(1,2,1),(1,3,2),(2,0,3),(2,1,-2),(2,2,2),(2,3,-1)]),
  .inl (0,0,1,2,[(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inr (33,0,![3,4,0,2,1]),
  .inl (0,0,1,2,[(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inr (28,1,![2,4,1,3,0]),
  .inr (1,0,![1,0,3,2,4]),
  .inr (1,1,![1,0,3,4,2]),
  .inr (30,0,![0,1,4,3,2]),
  .inl (0,0,1,2,[(1,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,2)]),
  .inl (0,0,2,4,[(1,0,1),(1,1,-2),(1,2,-1),(1,3,-1),(2,0,1),(2,1,1),(2,2,-2)]),
  .inr (5,1,![2,4,3,1,0]),
  .inl (0,1,3,2,[(1,0,-1),(1,3,-1),(2,0,1),(2,1,1)]),
  .inl (0,0,1,8,[(1,0,3),(1,1,-4),(1,2,2),(1,3,-1),(2,0,1),(2,1,-5),(2,2,-4),(2,3,-2)]),
  .inr (21,2,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb106valid : sweep orb106 reps2 (extensions orb106 pool) orb106data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb106step : advance orb106 reps2 :=
  step pool_mem (by simp [orb106]) (by decide +kernel) orb106valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb107 : Block := [anchor,(![1,2,3,4,0],![2,0,4,1,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb107data : List Witness := [
  .inr (3,2,![3,4,2,1,0]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inr (15,2,![4,2,0,1,3]),
  .inr (6,1,![4,3,2,0,1]),
  .inr (7,2,![3,2,0,4,1]),
  .inl (0,0,1,9,[(1,0,4),(1,1,-2),(1,2,2),(1,3,1),(2,0,3),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inr (33,2,![4,2,1,0,3]),
  .inr (14,2,![4,3,0,2,1]),
  .inr (23,2,![0,3,1,2,4]),
  .inr (23,2,![4,1,3,2,0]),
  .inl (0,0,1,8,[(1,0,2),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,3),(2,1,-3),(2,2,1),(2,3,2)]),
  .inr (22,2,![2,0,3,4,1]),
  .inl (0,2,3,3,[(1,0,-1),(1,1,-1),(1,2,1),(1,3,-1),(2,2,1),(2,3,-1)]),
  .inr (24,2,![3,4,1,0,2]),
  .inr (30,2,![3,4,1,0,2]),
  .inr (30,2,![1,0,3,4,2]),
  .inr (24,2,![1,0,3,4,2]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,8,[(1,0,3),(1,1,-2),(1,2,1),(1,3,2),(2,0,1),(2,1,-4),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,9,[(1,0,3),(1,1,-3),(1,2,-1),(1,3,1),(2,0,1),(2,1,-5),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,2),(1,1,-3),(1,2,1),(1,3,-1),(2,0,5),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,4,[(1,0,3),(1,2,1),(1,3,2),(2,0,1),(2,1,-2),(2,3,-1)]),
  .inl (0,0,2,4,[(1,0,3),(1,1,2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,4),(1,1,-1),(1,2,1),(1,3,2),(2,0,3),(2,1,-2),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,9,[(1,0,5),(1,1,-1),(1,2,2),(1,3,4),(2,0,2),(2,1,-4),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-2),(1,2,-1),(1,3,1),(2,0,1),(2,1,-1),(2,3,-2)]),
  .inr (15,0,![3,4,1,0,2]),
  .inr (27,2,![2,0,4,3,1]),
  .inr (10,2,![4,2,1,0,3]),
  .inr (6,0,![0,1,2,4,3]),
  .inr (15,2,![0,2,4,3,1]),
  .inr (33,2,![0,2,3,4,1]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,1,-2),(2,2,-1)]),
  .inr (7,2,![1,2,4,0,3]),
  .inr (10,2,![0,2,3,4,1]),
  .inr (27,2,![2,4,0,1,3]),
  .inr (15,1,![1,0,3,4,2]),
  .inr (14,2,![0,1,4,2,3]),
  .inr (22,2,![2,4,1,0,3]),
  .inl (0,0,1,4,[(1,0,3),(1,2,2),(1,3,1),(2,0,-1),(2,1,-3),(2,2,-2),(2,3,-2)]),
  .inl (0,0,4,4,[(1,0,1),(1,2,2),(1,3,1),(2,0,3),(2,1,1),(2,3,2)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb107valid : sweep orb107 reps2 (extensions orb107 pool) orb107data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb107step : advance orb107 reps2 :=
  step pool_mem (by simp [orb107]) (by decide +kernel) orb107valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb108 : Block := [anchor,(![1,2,3,4,0],![2,3,4,0,1])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb108data : List Witness := [
  .inr (7,0,![3,4,0,2,1]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inr (7,1,![4,3,2,0,1]),
  .inr (7,1,![3,2,1,4,0]),
  .inl (0,0,1,11,[(1,0,5),(1,1,-3),(1,2,1),(1,3,-1),(2,0,5),(2,1,-3),(2,2,1),(2,3,-1)]),
  .inl (0,0,1,5,[(1,0,1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,1,-1),(2,2,1),(2,3,-2)]),
  .inr (31,0,![4,0,1,3,2]),
  .inr (7,0,![4,0,1,3,2]),
  .inr (19,2,![4,3,0,1,2]),
  .inr (31,0,![2,3,4,1,0]),
  .inr (7,1,![0,4,3,1,2]),
  .inl (0,0,1,7,[(1,0,1),(1,1,-1),(1,2,-3),(1,3,-2),(2,0,4),(2,1,-2),(2,2,2),(2,3,3)]),
  .inl (0,0,1,5,[(1,0,3),(1,1,1),(1,2,-1),(1,3,2),(2,0,4),(2,1,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,7,[(1,0,3),(1,1,1),(1,2,-2),(1,3,2),(2,0,6),(2,1,-2),(2,2,3),(2,3,2)]),
  .inl (0,0,4,3,[(1,0,3),(1,1,2),(1,2,1),(2,1,1),(2,2,3),(2,3,2)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1),(2,3,1)]),
  .inl (0,0,1,7,[(1,0,5),(1,1,1),(1,2,-1),(1,3,3),(2,0,5),(2,1,-3),(2,2,3),(2,3,1)]),
  .inr (7,1,![1,0,4,2,3]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inr (19,2,![1,0,2,3,4]),
  .inl (0,0,1,3,[(1,1,-3),(1,2,-2),(1,3,-1),(2,0,2),(2,2,1),(2,3,-1)]),
  .inr (31,0,![0,1,2,4,3]),
  .inl (0,0,1,9,[(1,0,3),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,4),(2,1,-2),(2,2,2),(2,3,1)]),
  .inl (0,0,1,7,[(1,0,5),(1,1,-1),(1,2,1),(1,3,2),(2,0,4),(2,1,-2),(2,2,2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,2),(2,2,1)]),
  .inr (31,0,![3,4,0,2,1]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,2,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,2,1)]),
  .inr (7,0,![0,1,2,4,3]),
  .inl (0,0,1,3,[(1,0,2),(1,2,1),(1,3,-1),(2,1,-1),(2,2,1),(2,3,2)]),
  .inl (0,0,1,11,[(1,0,3),(1,1,-3),(1,2,-2),(1,3,-4),(2,0,4),(2,1,-4),(2,2,1),(2,3,2)]),
  .inl (0,0,1,5,[(1,0,2),(1,1,-1),(1,2,1),(1,3,-2),(2,0,2),(2,1,-1),(2,2,1),(2,3,3)]),
  .inr (7,0,![1,2,3,0,4]),
  .inl (0,0,3,3,[(1,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,3,-1)]),
  .inr (7,0,![2,3,4,1,0]),
  .inr (7,1,![2,1,0,3,4]),
  .inr (19,2,![3,2,4,0,1]),
  .inr (31,0,![1,2,3,0,4]),
  .inl (0,0,1,7,[(1,0,3),(1,1,-1),(1,2,1),(1,3,-2),(2,0,2),(2,1,-4),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,9,[(1,0,5),(1,1,-1),(1,2,2),(1,3,-2),(2,0,2),(2,1,-6),(2,2,-3),(2,3,-2)]),
  .inl (0,0,4,3,[(1,0,2),(1,1,1),(1,2,3),(1,3,2),(2,0,1),(2,1,-1),(2,2,-2)]),
  .inr (19,2,![0,4,1,2,3]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(1,3,-1),(2,0,1),(2,1,-1),(2,3,1)]),
  .inl (0,0,1,9,[(1,0,3),(1,1,-1),(1,2,1),(1,3,-3),(2,0,3),(2,1,-5),(2,2,-3),(2,3,-1)]),
  .inl (0,0,3,3,[(1,0,1),(1,1,1),(1,2,1),(1,3,-1),(2,0,1),(2,3,-1)]),
  .inr (19,2,![2,1,3,4,0])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb108valid : sweep orb108 reps2 (extensions orb108 pool) orb108data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb108step : advance orb108 reps2 :=
  step pool_mem (by simp [orb108]) (by decide +kernel) orb108valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb109 : Block := [anchor,(![1,2,3,4,0],![2,4,0,1,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb109data : List Witness := [
  .inr (8,2,![1,4,0,3,2]),
  .inl (0,0,3,2,[(1,0,1),(1,2,1),(2,0,2),(2,1,1),(2,2,1)]),
  .inr (32,2,![3,1,0,4,2]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-2),(1,2,2),(1,3,-1),(2,0,5),(2,1,-1),(2,2,1),(2,3,2)]),
  .inr (32,2,![4,1,2,3,0]),
  .inr (28,2,![1,4,3,2,0]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,4,2,[(1,0,1),(1,1,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inl (0,0,2,3,[(1,0,3),(1,1,2),(1,3,1),(2,1,-1),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,1),(1,1,-2),(1,2,-3),(1,3,-1),(2,0,4),(2,1,-3),(2,2,1),(2,3,2)]),
  .inl (0,0,1,2,[(1,1,-1),(1,2,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,8,[(1,0,4),(1,1,1),(1,2,-1),(1,3,3),(2,0,3),(2,1,-3),(2,2,2),(2,3,-1)]),
  .inl (0,0,1,4,[(1,0,1),(1,1,-1),(1,2,-2),(1,3,1),(2,0,1),(2,1,-1),(2,2,1),(2,3,-2)]),
  .inl (0,0,1,2,[(1,0,1),(1,3,1),(2,1,-1),(2,3,-1)]),
  .inr (22,1,![4,3,1,2,0]),
  .inr (23,0,![2,3,0,4,1]),
  .inr (26,0,![2,3,1,4,0]),
  .inr (8,2,![1,3,2,4,0]),
  .inl (0,0,1,4,[(1,0,3),(1,2,1),(1,3,2),(2,0,1),(2,1,-2),(2,3,-1)]),
  .inl (0,0,1,8,[(1,0,4),(1,1,-3),(1,2,1),(1,3,-1),(2,0,7),(2,1,1),(2,2,3),(2,3,2)]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,4,[(1,0,2),(1,2,1),(1,3,1),(2,0,2),(2,1,-1),(2,2,1)]),
  .inl (0,0,1,2,[(1,0,1),(1,2,1),(1,3,1),(2,0,1),(2,1,-1)]),
  .inr (22,0,![3,4,1,0,2]),
  .inr (11,1,![2,4,1,3,0]),
  .inr (23,1,![0,4,2,3,1]),
  .inl (0,0,1,7,[(1,0,3),(1,1,1),(1,2,-2),(1,3,2),(2,0,-2),(2,1,-6),(2,2,-1),(2,3,-4)]),
  .inr (28,2,![1,3,4,0,2]),
  .inr (9,0,![2,0,3,1,4]),
  .inl (0,0,4,2,[(1,0,2),(1,1,2),(1,2,1),(1,3,1),(2,0,1),(2,2,1)]),
  .inr (26,1,![0,4,1,3,2]),
  .inr (9,1,![0,2,4,1,3]),
  .inr (11,0,![0,3,1,4,2]),
  .inl (0,0,2,3,[(1,0,3),(1,1,2),(1,2,-1),(1,3,1),(2,0,-1),(2,1,-1),(2,3,-2)]),
  .inl (0,0,1,2,[(1,0,4),(1,1,2),(1,2,1),(1,3,1),(2,0,-1),(2,1,-2),(2,2,1),(2,3,-2)]),
  .inl (0,0,1,8,[(1,0,9),(1,1,2),(1,2,4),(1,3,3),(2,0,-3),(2,1,-7),(2,2,-2),(2,3,-6)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb109valid : sweep orb109 reps2 (extensions orb109 pool) orb109data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb109step : advance orb109 reps2 :=
  step pool_mem (by simp [orb109]) (by decide +kernel) orb109valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb110 : Block := [anchor,(![1,2,3,4,0],![3,4,0,1,2])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb110data : List Witness := [
  .inr (34,2,![4,1,3,2,0]),
  .inl (0,0,2,3,[(1,0,1),(1,2,-1),(2,0,1),(2,1,1),(2,2,-1)]),
  .inl (0,0,1,5,[(1,0,4),(1,1,-2),(1,2,2),(1,3,1),(2,0,3),(2,1,1),(2,2,-1),(2,3,2)]),
  .inr (25,0,![4,0,1,3,2]),
  .inr (10,0,![1,4,2,0,3]),
  .inr (10,0,![4,2,0,3,1]),
  .inr (25,0,![2,3,4,1,0]),
  .inr (10,1,![1,3,0,2,4]),
  .inr (10,1,![4,1,3,0,2]),
  .inr (10,1,![3,0,2,4,1]),
  .inr (34,2,![0,2,4,3,1]),
  .inl (0,0,2,3,[(1,0,1),(1,1,1),(1,2,-1),(2,0,1),(2,1,-1),(2,2,-1)]),
  .inl (0,0,2,3,[(1,0,1),(1,1,1),(1,2,-1),(1,3,1),(2,0,1),(2,2,-1),(2,3,-1)]),
  .inr (34,2,![1,3,0,4,2]),
  .inl (0,0,2,3,[(1,0,3),(1,1,1),(1,3,2),(2,1,1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,11,[(1,0,5),(1,1,-2),(1,2,-1),(1,3,2),(2,0,5),(2,1,-2),(2,2,-1),(2,3,2)]),
  .inl (0,0,1,9,[(1,0,8),(1,1,2),(1,2,1),(1,3,5),(2,0,2),(2,1,-5),(2,2,1),(2,3,-2)]),
  .inl (0,0,1,9,[(1,0,6),(1,1,1),(1,2,3),(1,3,5),(2,0,1),(2,1,-5),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,11,[(1,0,9),(1,1,1),(1,2,2),(1,3,6),(2,0,1),(2,1,-6),(2,2,-1),(2,3,-3)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,9,[(1,0,4),(1,1,-1),(1,2,-2),(1,3,1),(2,0,6),(2,1,-1),(2,2,1),(2,3,3)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,1),(1,2,3),(1,3,5),(2,0,1),(2,1,-5),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,1),(1,2,2),(1,3,3),(2,0,2),(2,1,-3),(2,2,-1),(2,3,1)]),
  .inl (0,0,1,5,[(1,0,2),(1,1,-1),(1,2,1),(1,3,3),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,7,[(1,0,2),(1,1,-3),(1,2,-1),(1,3,3),(2,0,3),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,9,[(1,0,4),(1,1,-3),(1,2,-1),(1,3,3),(2,0,3),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-2),(1,2,-1),(1,3,3),(2,0,2),(2,1,-3),(2,2,-1),(2,3,-2)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-1),(1,2,1),(1,3,3),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,3,[(1,0,2),(1,3,1),(2,0,1),(2,1,-1)]),
  .inr (25,0,![0,1,2,4,3]),
  .inr (25,0,![3,4,0,2,1]),
  .inl (0,0,3,3,[(1,0,1),(1,1,-1),(1,2,1),(1,3,-2),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (10,1,![2,4,1,3,0]),
  .inl (0,0,3,3,[(1,0,1),(1,1,2),(1,2,1),(1,3,1),(2,1,-1),(2,2,-2),(2,3,-3)]),
  .inr (34,2,![2,4,1,0,3]),
  .inl (0,0,1,5,[(1,0,3),(1,1,1),(1,2,-1),(1,3,2),(2,0,-2),(2,1,-4),(2,2,-1),(2,3,-3)]),
  .inr (10,0,![2,0,3,1,4]),
  .inl (0,0,2,3,[(1,0,1),(1,2,-1),(2,2,-2),(2,3,-1)]),
  .inr (34,2,![3,0,2,1,4]),
  .inr (10,1,![0,2,4,1,3]),
  .inr (10,0,![0,3,1,4,2]),
  .inr (10,0,![3,1,4,2,0]),
  .inr (25,0,![1,2,3,0,4]),
  .inl (0,0,2,3,[(1,1,1),(1,2,-2),(1,3,-1),(2,0,1),(2,1,-2),(2,3,-1)])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb110valid : sweep orb110 reps2 (extensions orb110 pool) orb110data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb110step : advance orb110 reps2 :=
  step pool_mem (by simp [orb110]) (by decide +kernel) orb110valid

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb111 : Block := [anchor,(![1,2,3,4,0],![4,0,1,2,3])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
def orb111data : List Witness := [
  .inr (6,2,![3,4,1,2,0]),
  .inr (29,2,![4,1,3,2,0]),
  .inl (0,0,3,3,[(1,1,-1),(1,2,1),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (6,2,![4,3,1,0,2]),
  .inr (6,2,![3,2,0,4,1]),
  .inl (0,0,1,11,[(1,0,4),(1,1,-4),(1,2,1),(1,3,2),(2,0,3),(2,1,-3),(2,2,-2),(2,3,-4)]),
  .inl (0,0,1,5,[(1,0,3),(1,1,1),(1,2,4),(1,3,2),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inr (6,2,![4,0,2,3,1]),
  .inr (16,2,![4,3,0,2,1]),
  .inr (6,2,![0,4,2,1,3]),
  .inr (29,2,![0,2,4,3,1]),
  .inr (29,2,![1,3,0,4,2]),
  .inl (0,0,1,7,[(1,0,5),(1,1,-1),(1,2,1),(1,3,2),(2,0,-3),(2,1,-5),(2,2,-2),(2,3,-4)]),
  .inl (0,0,1,5,[(1,0,4),(1,1,-2),(1,2,2),(1,3,1),(2,0,-3),(2,1,-1),(2,2,-4),(2,3,-2)]),
  .inl (0,0,1,7,[(1,0,6),(1,1,-2),(1,2,2),(1,3,3),(2,0,-5),(2,1,-3),(2,2,-4),(2,3,-6)]),
  .inl (0,1,4,3,[(1,2,-1),(1,3,1),(2,1,3),(2,2,2),(2,3,1)]),
  .inl (0,0,1,9,[(1,0,3),(1,1,-3),(1,2,-1),(1,3,-2),(2,0,3),(2,1,-3),(2,2,2),(2,3,4)]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-4),(1,2,2),(1,3,-1),(2,0,-1),(2,1,1),(2,2,-4),(2,3,2)]),
  .inr (6,2,![1,0,3,2,4]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inr (16,2,![1,0,2,4,3]),
  .inl (0,0,2,3,[(1,0,1),(1,1,1),(1,2,1),(1,3,2),(2,0,1),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inl (0,0,1,7,[(1,0,2),(1,1,-4),(1,2,1),(1,3,-1),(2,0,3),(2,1,1),(2,2,-2),(2,3,2)]),
  .inl (0,0,1,9,[(1,0,2),(1,1,-4),(1,2,-1),(1,3,1),(2,0,5),(2,1,-1),(2,2,2),(2,3,-2)]),
  .inl (0,0,1,3,[(1,0,1),(1,1,-1),(2,0,1),(2,1,-1)]),
  .inr (6,2,![0,1,3,4,2]),
  .inl (0,1,4,3,[(1,0,3),(1,1,3),(1,2,2),(1,3,1),(2,1,3),(2,2,2),(2,3,1)]),
  .inr (29,2,![2,4,1,0,3]),
  .inl (0,0,1,5,[(1,0,1),(1,1,-3),(1,2,-2),(1,3,-1),(2,0,1),(2,1,-3),(2,2,-2),(2,3,-1)]),
  .inl (0,0,1,11,[(1,0,5),(1,1,-3),(1,2,1),(1,3,-1),(2,0,1),(2,1,-5),(2,2,-2),(2,3,2)]),
  .inr (6,2,![1,2,4,0,3]),
  .inl (0,0,2,3,[(1,0,1),(1,1,-1),(1,2,-2),(1,3,-1),(2,0,1),(2,2,-2),(2,3,-1)]),
  .inr (6,2,![2,3,0,1,4]),
  .inr (29,2,![3,0,2,1,4]),
  .inr (6,2,![2,1,4,3,0]),
  .inr (16,2,![3,2,4,1,0]),
  .inl (0,0,1,7,[(1,0,4),(1,1,-2),(1,2,2),(1,3,1),(2,0,-1),(2,1,-3),(2,2,-4),(2,3,-2)]),
  .inl (0,0,1,9,[(1,0,6),(1,1,-2),(1,2,2),(1,3,3),(2,0,-3),(2,1,-5),(2,2,-4),(2,3,-6)]),
  .inl (0,0,3,3,[(1,1,-1),(1,2,-2),(1,3,-3),(2,0,3),(2,1,2),(2,2,1)]),
  .inr (16,2,![0,4,1,3,2]),
  .inl (0,0,4,3,[(1,0,2),(1,1,1),(1,2,2),(1,3,1),(2,0,2),(2,1,1),(2,3,1)]),
  .inl (0,0,1,9,[(1,0,4),(1,1,-4),(1,2,2),(1,3,-1),(2,0,1),(2,1,-1),(2,2,-4),(2,3,2)]),
  .inl (0,0,4,3,[(1,0,2),(1,1,1),(1,2,1),(1,3,1),(2,0,2),(2,1,1),(2,3,1)]),
  .inr (16,2,![2,1,3,0,4])]
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb111valid : sweep orb111 reps2 (extensions orb111 pool) orb111data = true := by decide +kernel
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem orb111step : advance orb111 reps2 :=
  step pool_mem (by simp [orb111]) (by decide +kernel) orb111valid

end ThreeTail.Orb

namespace ThreeTail.Orb

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
lemma in_final {g : Block} (h : Fits g) (m : g ∈ reps2) : ∃ n, Cert.Exact (Cert.table n) := by
  have a (n : Fin 35) : distinctRows (Cert.table n) = true := by
    fin_cases n <;> decide +kernel
  simp only [reps2,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨0,terminal (distinct_sound (a 0)) h⟩
  · exact ⟨1,terminal (distinct_sound (a 1)) h⟩
  · exact ⟨2,terminal (distinct_sound (a 2)) h⟩
  · exact ⟨3,terminal (distinct_sound (a 3)) h⟩
  · exact ⟨4,terminal (distinct_sound (a 4)) h⟩
  · exact ⟨5,terminal (distinct_sound (a 5)) h⟩
  · exact ⟨6,terminal (distinct_sound (a 6)) h⟩
  · exact ⟨7,terminal (distinct_sound (a 7)) h⟩
  · exact ⟨8,terminal (distinct_sound (a 8)) h⟩
  · exact ⟨9,terminal (distinct_sound (a 9)) h⟩
  · exact ⟨10,terminal (distinct_sound (a 10)) h⟩
  · exact ⟨11,terminal (distinct_sound (a 11)) h⟩
  · exact ⟨12,terminal (distinct_sound (a 12)) h⟩
  · exact ⟨13,terminal (distinct_sound (a 13)) h⟩
  · exact ⟨14,terminal (distinct_sound (a 14)) h⟩
  · exact ⟨15,terminal (distinct_sound (a 15)) h⟩
  · exact ⟨16,terminal (distinct_sound (a 16)) h⟩
  · exact ⟨17,terminal (distinct_sound (a 17)) h⟩
  · exact ⟨18,terminal (distinct_sound (a 18)) h⟩
  · exact ⟨19,terminal (distinct_sound (a 19)) h⟩
  · exact ⟨20,terminal (distinct_sound (a 20)) h⟩
  · exact ⟨21,terminal (distinct_sound (a 21)) h⟩
  · exact ⟨22,terminal (distinct_sound (a 22)) h⟩
  · exact ⟨23,terminal (distinct_sound (a 23)) h⟩
  · exact ⟨24,terminal (distinct_sound (a 24)) h⟩
  · exact ⟨25,terminal (distinct_sound (a 25)) h⟩
  · exact ⟨26,terminal (distinct_sound (a 26)) h⟩
  · exact ⟨27,terminal (distinct_sound (a 27)) h⟩
  · exact ⟨28,terminal (distinct_sound (a 28)) h⟩
  · exact ⟨29,terminal (distinct_sound (a 29)) h⟩
  · exact ⟨30,terminal (distinct_sound (a 30)) h⟩
  · exact ⟨31,terminal (distinct_sound (a 31)) h⟩
  · exact ⟨32,terminal (distinct_sound (a 32)) h⟩
  · exact ⟨33,terminal (distinct_sound (a 33)) h⟩
  · exact ⟨34,terminal (distinct_sound (a 34)) h⟩

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
lemma advance2 : ∀ g ∈ reps1, advance g reps2 := by
  intro g hg
  simp only [reps1,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact orb100step
  · exact orb101step
  · exact orb102step
  · exact orb103step
  · exact orb104step
  · exact orb105step
  · exact orb106step
  · exact orb107step
  · exact orb108step
  · exact orb109step
  · exact orb110step
  · exact orb111step

end ThreeTail.Orb

namespace ThreeTail
open Orb
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem cover (h : Fits [anchor]) : ∃ n : Fin 35, Cert.Exact (Cert.table n) := by
  obtain ⟨g,hg,hf⟩ := glue orb000step advance2 h
  exact in_final hf hg
end ThreeTail

namespace ThreeTail.Cert
open Function
theorem low00 : ¬ Exact (p00,s00) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p00).card) hi


theorem low01 : ¬ Exact (p01,s01) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p01).card) hi


theorem low02 : ¬ Exact (p02,s02) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p02).card) hi


theorem low03 : ¬ Exact (p03,s03) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p03).card) hi


theorem low04 : ¬ Exact (p04,s04) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p04).card) hi


theorem low05 : ¬ Exact (p05,s05) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p05).card) hi


theorem low06 : ¬ Exact (p06,s06) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p06).card) hi


theorem low07 : ¬ Exact (p07,s07) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p07).card) hi


theorem low08 : ¬ Exact (p08,s08) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p08).card) hi


theorem low09 : ¬ Exact (p09,s09) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p09).card) hi


theorem low10 : ¬ Exact (p10,s10) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p10).card) hi


theorem low11 : ¬ Exact (p11,s11) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p11).card) hi


theorem low12 : ¬ Exact (p12,s12) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p12).card) hi


theorem low13 : ¬ Exact (p13,s13) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p13).card) hi


theorem low14 : ¬ Exact (p14,s14) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p14).card) hi


def x15 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨-1,1,0,0⟩,⟨-2,2,0,0⟩,⟨-2,3,0,0⟩]
def y15 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,3,0,0⟩,⟨0,2,0,0⟩,⟨1,0,0,0⟩,⟨0,1,0,0⟩]
def z15 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,0,-1,0⟩,⟨0,0,-1,1⟩,⟨0,0,-2,2⟩,⟨0,0,-2,3⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check15 : check p15 x15 y15 z15 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject15 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p15 h i) = X (s15 h i) + Y (s15 h i))
    (h1 : ∀ h i, Z i + W (p15 h i) = Z (s15 h i) + W (s15 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p15 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p15 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 1 + Y 1 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 2 + Y 2 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 3 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 4 + Y 4 at e023
  have e024 := h0 2 4
  change X 4 + Y 0 = X 1 + Y 1 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 1 + W 1 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 2 + W 2 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 3 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 4 + W 4 at e123
  have e124 := h1 2 4
  change Z 4 + W 0 = Z 1 + W 1 at e124
  apply reject p15 x15 y15 z15 _ check15 X Y Z hx hy hz hu hd hc hcom ((Y 3 - Y 0) / 1) ((Y 4 - Y 0) / 1) ((W 3 - W 0) / 1) ((W 4 - W 0) / 1)
  · intro i
    fin_cases i <;> norm_num [x15,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y15,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z15,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

theorem low16 : ¬ Exact (p16,s16) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p16).card) hi


theorem low17 : ¬ Exact (p17,s17) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p17).card) hi


theorem low18 : ¬ Exact (p18,s18) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p18).card) hi


theorem low19 : ¬ Exact (p19,s19) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p19).card) hi


theorem low20 : ¬ Exact (p20,s20) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p20).card) hi


def x21 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-4,0,0,0⟩,⟨-3,0,0,0⟩,⟨-2,0,0,0⟩,⟨-5,0,0,0⟩]
def y21 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨2,0,0,0⟩,⟨5,0,0,0⟩,⟨3,0,0,0⟩,⟨4,0,0,0⟩]
def z21 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-4,0,0⟩,⟨0,-3,0,0⟩,⟨0,-2,0,0⟩,⟨0,-5,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check21 : check p21 x21 y21 z21 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject21 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p21 h i) = X (s21 h i) + Y (s21 h i))
    (h1 : ∀ h i, Z i + W (p21 h i) = Z (s21 h i) + W (s21 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p21 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p21 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 3 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 1 + Y 1 at e023
  have e024 := h0 2 4
  change X 4 + Y 2 = X 0 + Y 0 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 3 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 1 + W 1 at e123
  have e124 := h1 2 4
  change Z 4 + W 2 = Z 0 + W 0 at e124
  apply reject p21 x21 y21 z21 _ check21 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 4) ((W 4 - W 0) / 4) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x21,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y21,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z21,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

def x22 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨3,0,0,0⟩]
def y22 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨5,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩,⟨3,0,0,0⟩]
def z22 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,1,0,0⟩,⟨0,2,0,0⟩,⟨0,3,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check22 : check p22 x22 y22 z22 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject22 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p22 h i) = X (s22 h i) + Y (s22 h i))
    (h1 : ∀ h i, Z i + W (p22 h i) = Z (s22 h i) + W (s22 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p22 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p22 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 3 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 1 + Y 1 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 4 + Y 4 at e023
  have e024 := h0 2 4
  change X 4 + Y 0 = X 3 + Y 3 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 3 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 1 + W 1 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 4 + W 4 at e123
  have e124 := h1 2 4
  change Z 4 + W 0 = Z 3 + W 3 at e124
  apply reject p22 x22 y22 z22 _ check22 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 3) ((W 4 - W 0) / 3) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x22,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y22,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z22,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

def x23 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-3,0,0,0⟩,⟨-1,0,0,0⟩,⟨-4,0,0,0⟩,⟨-5,0,0,0⟩]
def y23 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-3,0,0,0⟩,⟨-2,0,0,0⟩,⟨-1,0,0,0⟩,⟨1,0,0,0⟩]
def z23 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-3,0,0⟩,⟨0,-1,0,0⟩,⟨0,-4,0,0⟩,⟨0,-5,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check23 : check p23 x23 y23 z23 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject23 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p23 h i) = X (s23 h i) + Y (s23 h i))
    (h1 : ∀ h i, Z i + W (p23 h i) = Z (s23 h i) + W (s23 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p23 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p23 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 1 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 3 = X 1 + Y 1 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 3 = X 4 + Y 4 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 1 + Y 1 at e023
  have e024 := h0 2 4
  change X 4 + Y 0 = X 3 + Y 3 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 1 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 3 = Z 1 + W 1 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 3 = Z 4 + W 4 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 1 + W 1 at e123
  have e124 := h1 2 4
  change Z 4 + W 0 = Z 3 + W 3 at e124
  apply reject p23 x23 y23 z23 _ check23 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 1) ((W 4 - W 0) / 1) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x23,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y23,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z23,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

def x24 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨-5,0,0,0⟩,⟨-3,0,0,0⟩,⟨-4,0,0,0⟩]
def y24 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨6,0,0,0⟩,⟨5,0,0,0⟩]
def z24 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,-5,0,0⟩,⟨0,-3,0,0⟩,⟨0,-4,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check24 : check p24 x24 y24 z24 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject24 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p24 h i) = X (s24 h i) + Y (s24 h i))
    (h1 : ∀ h i, Z i + W (p24 h i) = Z (s24 h i) + W (s24 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p24 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p24 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 1 + Y 1 at e013
  have e014 := h0 1 4
  change X 4 + Y 1 = X 2 + Y 2 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 3 + Y 3 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 2 + Y 2 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 4 + Y 4 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 1 + Y 1 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 1 + W 1 at e113
  have e114 := h1 1 4
  change Z 4 + W 1 = Z 2 + W 2 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 3 + W 3 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 2 + W 2 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 4 + W 4 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 1 + W 1 at e124
  apply reject p24 x24 y24 z24 _ check24 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 5) ((W 4 - W 0) / 5) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x24,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y24,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z24,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

theorem low25 : ¬ Exact (p25,s25) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p25).card) hi


theorem low26 : ¬ Exact (p26,s26) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p26).card) hi


def x27 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨-3,0,0,0⟩,⟨1,0,0,0⟩,⟨-2,0,0,0⟩]
def y27 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨5,0,0,0⟩,⟨6,0,0,0⟩,⟨4,0,0,0⟩,⟨3,0,0,0⟩]
def z27 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-1,0,0⟩,⟨0,-3,0,0⟩,⟨0,1,0,0⟩,⟨0,-2,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check27 : check p27 x27 y27 z27 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject27 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p27 h i) = X (s27 h i) + Y (s27 h i))
    (h1 : ∀ h i, Z i + W (p27 h i) = Z (s27 h i) + W (s27 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p27 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p27 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 1 + Y 1 at e013
  have e014 := h0 1 4
  change X 4 + Y 1 = X 2 + Y 2 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 3 + Y 3 at e020
  have e021 := h0 2 1
  change X 1 + Y 3 = X 2 + Y 2 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 4 + Y 4 at e023
  have e024 := h0 2 4
  change X 4 + Y 2 = X 1 + Y 1 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 1 + W 1 at e113
  have e114 := h1 1 4
  change Z 4 + W 1 = Z 2 + W 2 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 3 + W 3 at e120
  have e121 := h1 2 1
  change Z 1 + W 3 = Z 2 + W 2 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 4 + W 4 at e123
  have e124 := h1 2 4
  change Z 4 + W 2 = Z 1 + W 1 at e124
  apply reject p27 x27 y27 z27 _ check27 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 3) ((W 4 - W 0) / 3) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x27,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y27,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z27,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

def x28 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,0,0,0⟩,⟨-4,0,0,0⟩,⟨-5,0,0,0⟩,⟨-3,0,0,0⟩]
def y28 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,0,0,0⟩,⟨-1,0,0,0⟩,⟨2,0,0,0⟩,⟨1,0,0,0⟩]
def z28 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-2,0,0⟩,⟨0,-4,0,0⟩,⟨0,-5,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check28 : check p28 x28 y28 z28 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject28 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p28 h i) = X (s28 h i) + Y (s28 h i))
    (h1 : ∀ h i, Z i + W (p28 h i) = Z (s28 h i) + W (s28 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p28 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p28 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 3 + Y 3 at e011
  have e012 := h0 1 2
  change X 2 + Y 3 = X 4 + Y 4 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 1 + Y 1 at e013
  have e014 := h0 1 4
  change X 4 + Y 1 = X 2 + Y 2 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 4 + Y 4 at e020
  have e021 := h0 2 1
  change X 1 + Y 3 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 2 + Y 2 at e023
  have e024 := h0 2 4
  change X 4 + Y 2 = X 1 + Y 1 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 3 + W 3 at e111
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 4 + W 4 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 1 + W 1 at e113
  have e114 := h1 1 4
  change Z 4 + W 1 = Z 2 + W 2 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 4 + W 4 at e120
  have e121 := h1 2 1
  change Z 1 + W 3 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 2 + W 2 at e123
  have e124 := h1 2 4
  change Z 4 + W 2 = Z 1 + W 1 at e124
  apply reject p28 x28 y28 z28 _ check28 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 1) ((W 4 - W 0) / 1) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x28,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y28,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z28,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

theorem low29 : ¬ Exact (p29,s29) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p29).card) hi


def x30 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-3,0,0,0⟩,⟨-5,0,0,0⟩,⟨-6,0,0,0⟩,⟨-4,0,0,0⟩]
def y30 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩,⟨3,0,0,0⟩,⟨5,0,0,0⟩]
def z30 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-3,0,0⟩,⟨0,-5,0,0⟩,⟨0,-6,0,0⟩,⟨0,-4,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check30 : check p30 x30 y30 z30 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject30 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p30 h i) = X (s30 h i) + Y (s30 h i))
    (h1 : ∀ h i, Z i + W (p30 h i) = Z (s30 h i) + W (s30 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p30 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p30 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 4 + Y 4 at e011
  have e012 := h0 1 2
  change X 2 + Y 3 = X 1 + Y 1 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 1 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 4 + Y 4 at e020
  have e021 := h0 2 1
  change X 1 + Y 0 = X 3 + Y 3 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 0 + Y 0 at e022
  have e023 := h0 2 3
  change X 3 + Y 2 = X 1 + Y 1 at e023
  have e024 := h0 2 4
  change X 4 + Y 3 = X 2 + Y 2 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 4 + W 4 at e111
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 1 + W 1 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 1 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 4 + W 4 at e120
  have e121 := h1 2 1
  change Z 1 + W 0 = Z 3 + W 3 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 0 + W 0 at e122
  have e123 := h1 2 3
  change Z 3 + W 2 = Z 1 + W 1 at e123
  have e124 := h1 2 4
  change Z 4 + W 3 = Z 2 + W 2 at e124
  apply reject p30 x30 y30 z30 _ check30 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 5) ((W 4 - W 0) / 5) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x30,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y30,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z30,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

theorem low31 : ¬ Exact (p31,s31) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p31).card) hi


def x32 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-2,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨-1,0,0,0⟩]
def y32 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨5,0,0,0⟩,⟨4,0,0,0⟩,⟨2,0,0,0⟩,⟨3,0,0,0⟩]
def z32 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-2,0,0⟩,⟨0,1,0,0⟩,⟨0,2,0,0⟩,⟨0,-1,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check32 : check p32 x32 y32 z32 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject32 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p32 h i) = X (s32 h i) + Y (s32 h i))
    (h1 : ∀ h i, Z i + W (p32 h i) = Z (s32 h i) + W (s32 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p32 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p32 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 4 + Y 4 at e011
  have e012 := h0 1 2
  change X 2 + Y 3 = X 1 + Y 1 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 1 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 2 + Y 2 at e020
  have e021 := h0 2 1
  change X 1 + Y 3 = X 0 + Y 0 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 4 + Y 4 at e023
  have e024 := h0 2 4
  change X 4 + Y 2 = X 1 + Y 1 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 4 + W 4 at e111
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 1 + W 1 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 1 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 2 + W 2 at e120
  have e121 := h1 2 1
  change Z 1 + W 3 = Z 0 + W 0 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 4 + W 4 at e123
  have e124 := h1 2 4
  change Z 4 + W 2 = Z 1 + W 1 at e124
  apply reject p32 x32 y32 z32 _ check32 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 3) ((W 4 - W 0) / 3) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x32,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y32,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z32,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

def x33 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-4,0,0,0⟩,⟨-6,0,0,0⟩,⟨-5,0,0,0⟩,⟨-3,0,0,0⟩]
def y33 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨-1,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩]
def z33 : Fin 5 → V := ![⟨0,0,0,0⟩,⟨0,-4,0,0⟩,⟨0,-6,0,0⟩,⟨0,-5,0,0⟩,⟨0,-3,0,0⟩]

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 80000 in
theorem check33 : check p33 x33 y33 z33 [3, 0, 2, 1] = false := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem reject33 (X Y Z W : Fin 5 → ℚ) (hx : Injective X) (hy : Injective Y)
    (hz : Injective Z) (hd : Injective fun i => X i - Z i) (hu : Injective fun i => X i + Y i)
    (h0 : ∀ h i, X i + Y (p33 h i) = X (s33 h i) + Y (s33 h i))
    (h1 : ∀ h i, Z i + W (p33 h i) = Z (s33 h i) + W (s33 h i))
    (hc : ∀ j, ∃ k, ∀ h, (∃ i, Z i + Y (p33 h i) = k) ↔ h ≠ j)
    (hcom : ∃ k, ∀ h, ∃ i, Z i + Y (p33 h i) = k) : False := by
  have e011 := h0 1 1
  change X 1 + Y 2 = X 4 + Y 4 at e011
  have e012 := h0 1 2
  change X 2 + Y 3 = X 1 + Y 1 at e012
  have e013 := h0 1 3
  change X 3 + Y 4 = X 2 + Y 2 at e013
  have e014 := h0 1 4
  change X 4 + Y 1 = X 3 + Y 3 at e014
  have e020 := h0 2 0
  change X 0 + Y 1 = X 4 + Y 4 at e020
  have e021 := h0 2 1
  change X 1 + Y 3 = X 2 + Y 2 at e021
  have e022 := h0 2 2
  change X 2 + Y 4 = X 3 + Y 3 at e022
  have e023 := h0 2 3
  change X 3 + Y 0 = X 1 + Y 1 at e023
  have e024 := h0 2 4
  change X 4 + Y 2 = X 0 + Y 0 at e024
  have e111 := h1 1 1
  change Z 1 + W 2 = Z 4 + W 4 at e111
  have e112 := h1 1 2
  change Z 2 + W 3 = Z 1 + W 1 at e112
  have e113 := h1 1 3
  change Z 3 + W 4 = Z 2 + W 2 at e113
  have e114 := h1 1 4
  change Z 4 + W 1 = Z 3 + W 3 at e114
  have e120 := h1 2 0
  change Z 0 + W 1 = Z 4 + W 4 at e120
  have e121 := h1 2 1
  change Z 1 + W 3 = Z 2 + W 2 at e121
  have e122 := h1 2 2
  change Z 2 + W 4 = Z 3 + W 3 at e122
  have e123 := h1 2 3
  change Z 3 + W 0 = Z 1 + W 1 at e123
  have e124 := h1 2 4
  change Z 4 + W 2 = Z 0 + W 0 at e124
  apply reject p33 x33 y33 z33 _ check33 X Y Z hx hy hz hu hd hc hcom ((Y 4 - Y 0) / 2) ((W 4 - W 0) / 2) (0:ℚ) (0:ℚ)
  · intro i
    fin_cases i <;> norm_num [x33,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [y33,ev] <;>
      linarith! only [e011, e012, e013, e014, e020, e021, e022, e023, e024]
  · intro i
    fin_cases i <;> norm_num [z33,ev] <;>
      linarith! only [e111, e112, e113, e114, e120, e121, e122, e123, e124]

theorem low34 : ¬ Exact (p34,s34) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  exact (by decide +kernel : ¬ 13 < (edges p34).card) hi



set_option maxHeartbeats 1600000 in
theorem rejectAll (n : Fin 35) : ¬ Exact (table n) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  fin_cases n
  · exact low00 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low01 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low02 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low03 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low04 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low05 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low06 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low07 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low08 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low09 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low10 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low11 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low12 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low13 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low14 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact reject15 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact low16 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low17 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low18 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low19 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low20 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact reject21 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact reject22 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact reject23 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact reject24 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact low25 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact low26 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact reject27 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact reject28 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact low29 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact reject30 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact low31 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
  · exact reject32 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact reject33 X Y Z W hx hy hz hd hu h0 h1 hc hcom
  · exact low34 ⟨X,Y,Z,W,hx,hy,hz,hd,hu,h0,h1,hc,hcom,hi⟩
end ThreeTail.Cert

open Function Finset ThreeTail
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro x y z w p c d T L hx hy hz _ hd _ hu hs hcover _ hcommon
  by_contra! hi
  obtain ⟨n,hn⟩ := cover (Orb.launch x y z w p c d hx hy hz hd hu hs hcover hcommon hi)
  exact Cert.rejectAll n hn
