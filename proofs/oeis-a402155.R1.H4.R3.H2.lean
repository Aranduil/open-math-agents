import OMAReductions.R_oeis_a402155_R1_H4_R3
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng) with OpenAI Codex (GPT-6).
-- Source: https://oeis.org/A402155
-- See https://github.com/Magicalliuning/math-research-supplements/tree/dfea59907d84d8b4f5e6ba4c4cd1a39194ddb58a/increments/rotor
-- Uses: Ho2ru, parent board note 2743439, and @kamn, PR 188176 and the H1 forest.

noncomputable section

/-!
A finite weighted last-exit inequality for A402155. Liuning Peng
(@Magicalliuning) with OpenAI Codex. Apache-2.0.
The following compass definitions and local lemmas are from @kamn's
proof of oeis-a402155.R1.H1, lines 225-227, 235-237, 246-301 and 318-328,
lefttosolve2/open-math-agents at 2297210169477f398f5c13ab96d9801c164cf052.
Namespace changed. Omitted a redundant tactic. The injectivity and cut arguments below adapt the
same file's strip argument to a closed finite dual rectangle.
-/
namespace RotorDual
open Finset
abbrev Pt := ℤ × ℤ
/-- A dual edge, coded by its base face and whether its dual direction is horizontal. -/
abbrev Edge := Bool × Pt
def edgeTip : Edge → Pt
  | (true,(x,y)) => (x+1,y)
  | (false,(x,y)) => (x,y+1)
def sw (v : Pt) : Pt := (v.1-1,v.2-1)
def se (v : Pt) : Pt := (v.1,v.2-1)
def ne (v : Pt) : Pt := v
def nw (v : Pt) : Pt := (v.1-1,v.2)

inductive Compass | south | east | north | west deriving DecidableEq
open Compass

def incident (v : Pt) : Compass → Edge
  | south => (true, sw v)
  | east  => (false,se v)
  | north => (true, nw v)
  | west  => (false,sw v)

def neighbor (v : Pt) : Compass → Pt
  | south => (v.1,v.2-1)
  | east  => (v.1+1,v.2)
  | north => (v.1,v.2+1)
  | west  => (v.1-1,v.2)

def opposite : Compass → Compass
  | south => north
  | east => west
  | north => south
  | west => east

def lastDir (side : Bool) (u : ℕ) : Compass :=
  if u%4=0 then (if side then west else east)
  else if u%4=1 then south
  else if u%4=2 then (if side then east else west) else north

def faceMark (side : Bool) (u : ℕ) (p : Pt) : Pt :=
  if u%4=0 then (if side then sw p else se p)
  else if u%4=1 then (if side then se p else sw p)
  else if u%4=2 then (if side then ne p else nw p)
  else if side then nw p else ne p

def touching (s : Finset Pt) (e : Edge) : Prop := e.2 ∈ s ∨ edgeTip e ∈ s

def boundary (s : Finset Pt) (e : Edge) : Prop := ¬ (e.2 ∈ s ↔ edgeTip e ∈ s)

theorem incident_ends (p : Pt) (d : Compass) :
    incident (neighbor p d) (opposite d) = incident p d := by
  cases d <;> simp [incident,neighbor,opposite,sw,se,nw]

theorem incident_classify {p q : Pt} {d e : Compass} (h : incident p d = incident q e) :
    (p=q ∧ d=e) ∨ (q=neighbor p d ∧ e=opposite d) := by
  rcases p with ⟨x,y⟩; rcases q with ⟨a,b⟩
  cases d <;> cases e <;> simp_all [incident,neighbor,opposite,sw,se,nw]

theorem marker_adjacent (side : Bool) (u : ℕ) (v : Pt) :
    faceMark side u v = (incident v (lastDir side u)).2 ∨
    faceMark side u v = edgeTip (incident v (lastDir side u)) := by
  rcases v with ⟨x,y⟩; have h := Nat.mod_lt u (by decide : 0<4)
  interval_cases z : u%4 <;> cases side <;>
    simp [faceMark,lastDir,z,incident,edgeTip,sw,se,nw,ne]
/-- A binary labeling around a vertex cannot change on only one side. -/
theorem boundary_another (s : Finset Pt) (v : Pt) (d : Compass)
    (h : boundary s (incident v d)) :
    ∃ e : Compass, e ≠ d ∧ boundary s (incident v e) := by
  classical
  rcases v with ⟨x,y⟩
  by_contra bad
  have stay (e : Compass) (ne : e≠d) : ¬ boundary s (incident (x,y) e) :=
    fun cut => bad ⟨e,ne,cut⟩
  have a := stay south; have b := stay east; have c := stay north; have f := stay west
  cases d <;> simp [boundary,incident,edgeTip,sw,se,nw] at h a b c f <;> tauto

def verts (R : ℤ) := Icc (1-R) R ×ˢ Icc (1:ℤ) R
def faces (R : ℤ) := Icc (-R) R ×ˢ Icc (0:ℤ) R
def hedges (R : ℤ) : Finset Edge := {true} ×ˢ Icc (-R) (R-1) ×ˢ Icc (0:ℤ) R
def vedges (R : ℤ) : Finset Edge := {false} ×ˢ Icc (-R) R ×ˢ Icc (0:ℤ) (R-1)
def edges (R : ℤ) := hedges R ∪ vedges R

variable {R : ℤ}

theorem disjoint_hv (R : ℤ) : Disjoint (hedges R) (vedges R) := by
  rw [disjoint_left]
  simp [hedges,vedges]

theorem counts (hR : 1 ≤ R) :
    (edges R).card + 1 = (verts R).card + (faces R).card := by
  rw [edges, card_union_of_disjoint (disjoint_hv _)]
  simp only [verts,faces,hedges,vedges,card_product,card_singleton,one_mul,Int.card_Icc]
  have ha : (R-1+1- -R).toNat = 2*R.toNat := by omega
  have hb : (R+1-0).toNat = R.toNat+1 := by omega
  have hc : (R+1- -R).toNat = 2*R.toNat+1 := by omega
  have hd : (R-1+1-0).toNat = R.toNat := by omega
  have he : (R+1-(1-R)).toNat = 2*R.toNat := by omega
  have hf : (R+1-1).toNat = R.toNat := by omega
  rw [ha,hb,hc,hd,he,hf]
  ring

theorem incident_mem {v : Pt} (hv : v ∈ verts R) (d : Compass) : incident v d ∈ edges R := by
  rcases v with ⟨x,y⟩
  cases d <;> simp [verts,edges,hedges,vedges,incident,sw,se,nw] at * <;> omega

private theorem crossing {s : Finset Pt} {r : Pt} (valid : s ⊆ faces R)
    (hr : r ∈ faces R) (miss : r ∉ s) (hs : s.Nonempty) :
    ∃ e ∈ edges R, boundary s e := by
  rcases r with ⟨a,b⟩
  let dist (p : Pt) := |p.1-a| + |p.2-b|
  obtain ⟨⟨x,y⟩,h,least⟩ := s.exists_min_image dist hs
  have vf := valid h
  simp only [faces,mem_product,mem_Icc] at hr vf
  by_cases u : x<a
  · refine ⟨(true,x,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mp h)
    simp only [edgeTip,dist,abs_of_nonpos (show x+1-a≤0 by omega),
      abs_of_nonpos (show x-a≤0 by omega)] at t
    omega
  by_cases l : a<x
  · refine ⟨(true,x-1,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mpr (by simpa [edgeTip] using h))
    simp only [dist,abs_of_nonneg (show 0≤x-1-a by omega),
      abs_of_nonneg (show 0≤x-a by omega)] at t
    omega
  by_cases u' : y<b
  · refine ⟨(false,x,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mp h)
    simp only [edgeTip,dist,abs_of_nonpos (show y+1-b≤0 by omega),
      abs_of_nonpos (show y-b≤0 by omega)] at t
    omega
  by_cases l' : b<y
  · refine ⟨(false,x,y-1),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mpr (by simpa [edgeTip] using h))
    simp only [dist,abs_of_nonneg (show 0≤y-1-b by omega),
      abs_of_nonneg (show 0≤y-b by omega)] at t
    omega
  exact (miss (by rwa [show a=x by omega,show b=y by omega])).elim

def Ranked (R : ℤ) (d : Pt → Compass) (rank : Pt → ℤ) : Prop :=
  ∀ v ∈ verts R, neighbor v (d v) ∈ verts R → rank v < rank (neighbor v (d v))

def chosen (d : Pt → Compass) (v : Pt) := incident v (d v)
def free (R : ℤ) (d : Pt → Compass) := edges R \ (verts R).image (chosen d)

variable {d : Pt → Compass} {rank : Pt → ℤ}

theorem chosen_inj (grow : Ranked R d rank) :
    Set.InjOn (chosen d) (verts R : Set Pt) := by
  intro p hp q hq eq
  rcases incident_classify eq with ⟨r,_⟩|⟨r,_⟩
  · exact r
  rcases incident_classify eq.symm with ⟨r,_⟩|⟨t,_⟩
  · exact r.symm
  have l := grow p hp (r ▸ hq)
  have h := grow q hq (t ▸ hp)
  rw [←r] at l
  rw [←t] at h
  exact (l.not_ge h.le).elim

theorem free_crossing {s : Finset Pt} {r : Pt} (grow : Ranked R d rank)
    (valid : s ⊆ faces R) (hr : r ∈ faces R) (miss : r ∉ s) (hs : s.Nonempty) :
    ∃ e ∈ free R d, boundary s e := by
  classical
  by_contra bad
  have claimed (e : Edge) (he : e ∈ edges R) (h : boundary s e) :
      ∃ v ∈ verts R, chosen d v=e := by
    by_contra no
    exact bad ⟨e,mem_sdiff.mpr ⟨he,fun t => no (mem_image.mp t)⟩,h⟩
  let cut := (verts R).filter fun v => boundary s (chosen d v)
  obtain ⟨e,he,be⟩ := crossing valid hr miss hs
  obtain ⟨v,hv,ve⟩ := claimed e he be
  have nc : cut.Nonempty := ⟨v,mem_filter.mpr ⟨hv,ve ▸ be⟩⟩
  obtain ⟨p,pc,least⟩ := cut.exists_min_image rank nc
  obtain ⟨hp,cp⟩ := mem_filter.mp pc
  obtain ⟨a,other,bd⟩ := boundary_another s p (d p) cp
  obtain ⟨w,hw,we⟩ := claimed _ (incident_mem hp a) bd
  have wc : w ∈ cut := mem_filter.mpr ⟨hw,we ▸ bd⟩
  have lo := least w wc
  rcases incident_classify we with ⟨eq,dd⟩|⟨eq,_⟩
  · subst w; exact other dd.symm
  · have hi := grow w hw (eq ▸ hp)
    rw [←eq] at hi
    exact hi.not_ge lo

end RotorDual

/-!
Finite rooted weighted tree comparison. Liuning Peng (@Magicalliuning)
with OpenAI Codex. Apache-2.0. See Dual.lean for the local cut argument.
-/
namespace RotorDual
open Finset Compass

variable {R : ℤ} {d : Pt → Compass} {rank : Pt → ℤ}

def low (ψ : Pt → ℤ) (e : Edge) := min (ψ e.2) (ψ (edgeTip e))

private theorem cut_face {s : Finset Pt} {e : Edge} (h : boundary s e) (ψ : Pt → ℤ) :
    ∃ f ∈ s, ¬ touching (s.erase f) e ∧ low ψ e ≤ ψ f := by
  by_cases a : e.2 ∈ s
  · have b : edgeTip e ∉ s := fun b => h (iff_of_true a b)
    refine ⟨e.2,a,?_,min_le_left _ _⟩
    rintro (m|m)
    · exact (mem_erase.mp m).1 rfl
    · exact b (mem_erase.mp m).2
  · have b : edgeTip e ∈ s := by by_contra b; exact h (iff_of_false a b)
    refine ⟨edgeTip e,b,?_,min_le_right _ _⟩
    rintro (m|m)
    · exact a (mem_erase.mp m).2
    · exact (mem_erase.mp m).1 rfl

/-- Every set of non-root faces can be paid for by equally many free edges,
each touching the set. No sign condition on the weights is required. -/
private theorem matching {r : Pt} (grow : Ranked R d rank) (hr : r ∈ faces R)
    (ψ : Pt → ℤ) (s : Finset Pt) (valid : s ⊆ faces R) (miss : r ∉ s) :
    ∃ A ⊆ free R d, A.card = s.card ∧ (∀ e ∈ A, touching s e) ∧
      ∑ e ∈ A, low ψ e ≤ ∑ f ∈ s, ψ f := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨e,he,bd⟩ := free_crossing grow valid hr miss hs
      obtain ⟨f,hf,absent,le⟩ := cut_face bd ψ
      have sub := erase_subset f s
      obtain ⟨A,ha,card,touch,est⟩ := ih (s.erase f) (erase_ssubset hf)
        (sub.trans valid) (fun z => miss (sub z))
      have ne : e ∉ A := fun h => absent (touch e h)
      refine ⟨insert e A,insert_subset he ha,?_,?_,?_⟩
      · rw [card_insert_of_notMem ne,card,card_erase_add_one hf]
      · intro g hg
        rcases mem_insert.mp hg with rfl|m
        · by_contra bad
          simp only [touching,not_or] at bad
          exact bd (iff_of_false bad.1 bad.2)
        · exact (touch g m).imp (fun x => sub x) (fun x => sub x)
      · rw [sum_insert ne,← add_sum_erase _ ψ hf]
        exact add_le_add le est
    · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp hs]⟩

/-- The sharp weighted cut inequality, including the arbitrary root rebate. -/
theorem weighted (hR : 1 ≤ R) (grow : Ranked R d rank)
    {mark : Pt → Pt} (adj : ∀ v, mark v = (chosen d v).2 ∨ mark v = edgeTip (chosen d v))
    (ψ : Pt → ℤ) {r : Pt} (hr : r ∈ faces R) :
    ∑ e ∈ edges R, low ψ e ≤
      (∑ v ∈ verts R, ψ (mark v)) + (∑ f ∈ faces R, ψ f) - ψ r := by
  let sel := (verts R).image (chosen d)
  have sub : sel ⊆ edges R := by
    intro e h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact incident_mem hv _
  have sc : sel.card = (verts R).card := card_image_of_injOn (chosen_inj grow)
  obtain ⟨A,ha,ca,_,est⟩ := matching grow hr ψ _ (erase_subset r _) (notMem_erase _ _)
  have eq : A = free R d := by
    apply eq_of_subset_of_card_le ha
    change (edges R \ sel).card ≤ A.card
    rw [card_sdiff_of_subset sub,sc,ca,card_erase_of_mem hr]
    have := counts hR
    omega
  rw [eq] at est
  have onSel : ∑ e ∈ sel, low ψ e ≤ ∑ v ∈ verts R, ψ (mark v) := by
    unfold sel
    rw [sum_image (chosen_inj grow)]
    refine sum_le_sum fun v _ => ?_
    rcases adj v with h|h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
  have all : (∑ e ∈ free R d, low ψ e) + (∑ e ∈ sel, low ψ e) =
      ∑ e ∈ edges R, low ψ e := sum_sdiff sub
  rw [← all,← sum_erase_add _ ψ hr,← add_assoc,add_sub_cancel_right,add_comm]
  exact add_le_add onSel est

theorem ranked_weight (hR : 1 ≤ R) {u : Pt → ℕ}
    (grow : Ranked R (fun v => lastDir true (u v)) rank) (ψ : Pt → ℤ) {r : Pt}
    (hr : r ∈ faces R) :
    ∑ e ∈ edges R, low ψ e ≤
      (∑ v ∈ verts R, ψ (faceMark true (u v) v)) + (∑ f ∈ faces R, ψ f) - ψ r :=
  weighted hR grow (mark := fun v => faceMark true (u v) v)
    (fun v => marker_adjacent true (u v) v) ψ hr

end RotorDual

/-!
Actual edge conventions, rotor telescoping and the three zero sides.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
namespace RotorDual
open Finset Compass

variable {R : ℤ} {u : Pt → ℕ} {ψ : Pt → ℤ}

def Supported (R : ℤ) (u : Pt → ℕ) := ∀ v, v ∉ verts R → u v = 0
def Vanish (R : ℤ) (ψ : Pt → ℤ) :=
  ∀ f ∈ faces R, f.1 = -R ∨ f.1 = R ∨ f.2 = R → ψ f = 0

def along : Compass → Bool
  | south | north => true
  | east | west => false

def org (e : Edge) : Compass → Pt
  | south => (e.2.1+1,e.2.2+1)
  | east => (e.2.1,e.2.2+1)
  | north => (e.2.1+1,e.2.2)
  | west => (e.2.1+1,e.2.2+1)

def paid (t : ℕ) : Compass → ℤ
  | south => ((t:ℤ)+3)/4
  | east => ((t:ℤ)+2)/4
  | north => ((t:ℤ)+1)/4
  | west => (t:ℤ)/4

def stake (u : Pt → ℕ) (d : Compass) (e : Edge) :=
  if e.1 = along d then paid (u (org e d)) d else 0

/-- The oriented edge current. A horizontal dual edge represents a south
step and a vertical dual edge an east step. -/
def J (u : Pt → ℕ) (e : Edge) :=
  stake u south e + stake u east e - stake u north e - stake u west e

theorem southJ (u : Pt → ℕ) (x y : ℤ) :
    J u (true,x,y) = ((u (x+1,y+1):ℤ)+3)/4 - ((u (x+1,y):ℤ)+1)/4 := by
  simp [J,stake,along,org,paid]

theorem eastJ (u : Pt → ℕ) (x y : ℤ) :
    J u (false,x,y) = ((u (x,y+1):ℤ)+2)/4 - (u (x+1,y+1):ℤ)/4 := by
  simp [J,stake,along,org,paid]

def diff (ψ : Pt → ℤ) (e : Edge) := ψ (edgeTip e) - ψ e.2

private theorem back (v : Pt) (d : Compass) :
    org (incident v d) d = v ∧ (incident v d).1 = along d := by
  rcases v with ⟨x,y⟩
  cases d <;> simp [incident,along,org,sw,se,nw]

theorem reindex (R : ℤ) (d : Compass) (f : Edge → ℤ)
    (mode : ∀ e ∈ edges R, e.1 ≠ along d → f e = 0)
    (off : ∀ e ∈ edges R, e.1 = along d → org e d ∉ verts R → f e = 0) :
    ∑ e ∈ edges R, f e = ∑ v ∈ verts R, f (incident v d) := by
  let i (v : Pt) := incident v d
  have inj : Set.InjOn i (verts R : Set Pt) := by
    intro p _ q _ h
    have k := congrArg (fun e => org e d) h
    simpa only [i,(back _ d).1] using k
  have sub : (verts R).image i ⊆ edges R := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact incident_mem hv d
  have eq : ∑ e ∈ (verts R).image i, f e = ∑ e ∈ edges R, f e := by
    apply sum_subset sub
    intro e he hn
    by_cases h : e.1 = along d
    · apply off e he h
      intro inside
      apply hn
      refine mem_image.mpr ⟨org e d,inside,?_⟩
      rcases e with ⟨b,x,y⟩
      cases d <;> simp [i,along,incident,org,sw,se,nw] at h ⊢ <;> simp [h]
    · exact mode e he h
  rw [← eq,sum_image inj]

private theorem directional (hu : Supported R u) (ψ : Pt → ℤ) (d : Compass) :
    ∑ e ∈ edges R, stake u d e * diff ψ e =
      ∑ v ∈ verts R, paid (u v) d * diff ψ (incident v d) := by
  rw [reindex R d]
  · apply sum_congr rfl
    intro v _
    rw [stake,if_pos (back v d).2,(back v d).1]
  · intro e _ ne; simp [stake,ne]
  · intro e _ h ho
    rw [stake,if_pos h,hu _ ho]
    cases d <;> norm_num [paid]

private theorem rotation (ψ : Pt → ℤ) (v : Pt) (t : ℕ) :
    paid t south * diff ψ (incident v south) + paid t east * diff ψ (incident v east)
    - paid t north * diff ψ (incident v north) - paid t west * diff ψ (incident v west) =
    ψ (faceMark true t v) - ψ (sw v) := by
  rcases v with ⟨x,y⟩
  have h := Nat.mod_lt t (by decide : 0 < 4)
  interval_cases z : t%4 <;>
    simp [faceMark,z,diff,incident,sw,se,nw,ne,edgeTip,paid] <;>
    rw [show ((t:ℤ)+3)/4 = (t:ℤ)/4 + (if t%4 = 0 then 0 else 1) by omega,
        show ((t:ℤ)+2)/4 = (t:ℤ)/4 + (if 2 ≤ t%4 then 1 else 0) by omega,
        show ((t:ℤ)+1)/4 = (t:ℤ)/4 + (if t%4 = 3 then 1 else 0) by omega] <;>
    norm_num [z] <;> ring

theorem curl (hu : Supported R u) (ψ : Pt → ℤ) :
    ∑ e ∈ edges R, J u e * diff ψ e =
    ∑ v ∈ verts R, (ψ (faceMark true (u v) v) - ψ (sw v)) := by
  simp only [J,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,directional hu]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun v _ => rotation ψ v (u v))

end RotorDual

/-!
A rooted lower bound for the biased current energy. Liuning Peng
(@Magicalliuning) with OpenAI Codex. Apache-2.0.
The unrooted minimization principle was proposed by Ho2ru,
Left to Solve board note 2743439. Here we keep the root term and
the full integral excess of edge differences.
-/
namespace RotorDual
open Finset Compass
variable {R : ℤ} {ψ : Pt → ℤ}

lemma total_sw (h : Vanish R ψ) :
    ∑ v ∈ verts R, ψ (sw v) = ∑ f ∈ faces R, ψ f := by
  have inj : Set.InjOn sw (verts R : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
    simpa [sw] using e
  rw [← sum_image inj]
  apply sum_subset
  · intro f hf
    obtain ⟨⟨x,y⟩,hv,rfl⟩ := mem_image.mp hf
    simp [verts,faces,sw] at hv ⊢
    omega
  · rintro ⟨x,y⟩ hf hm
    apply h _ hf
    by_contra hr
    apply hm
    refine mem_image.mpr ⟨(x+1,y+1),?_,by simp [sw]⟩
    simp [verts,faces] at hf hr ⊢
    omega

lemma total_se (h : Vanish R ψ) :
    ∑ v ∈ verts R, ψ (se v) = ∑ f ∈ faces R, ψ f := by
  have inj : Set.InjOn se (verts R : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
    simpa [se] using e
  rw [← sum_image inj]
  apply sum_subset
  · intro f hf
    obtain ⟨⟨x,y⟩,hv,rfl⟩ := mem_image.mp hf
    simp [verts,faces,se] at hv ⊢
    omega
  · rintro ⟨x,y⟩ hf hm
    apply h _ hf
    by_contra hr
    apply hm
    refine mem_image.mpr ⟨(x,y+1),?_,by simp [se]⟩
    simp [verts,faces] at hf hr ⊢
    omega

def bias (e : Edge) : ℤ := if e.1 then 0 else 1

private theorem half_h (h : Vanish R ψ) :
    ∑ e ∈ edges R, (if e.1 then ψ e.2 + ψ (edgeTip e) else 0) =
    (∑ v ∈ verts R, ψ (sw v)) + ∑ v ∈ verts R, ψ (se v) := by
  rw [reindex R south]
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    simp [incident,sw,se,edgeTip]
  · rintro ⟨b,x,y⟩ _ ne
    simp [along] at ne
    simp [ne]
  · rintro ⟨b,x,y⟩ he eq out
    change b = true at eq
    subst b
    simp [edges,hedges,vedges] at he
    simp [org,verts] at out
    have a := h (x,y) (by simp [faces]; omega) (by simp only; omega)
    have b' := h (x+1,y) (by simp [faces]; omega) (by simp only; omega)
    simp [edgeTip,a,b']

private theorem half_v (h : Vanish R ψ) :
    ∑ e ∈ edges R, (if e.1 then 0 else 2 * ψ e.2) =
    2 * ∑ v ∈ verts R, ψ (sw v) := by
  rw [reindex R west]
  · simp [incident,mul_sum]
  · rintro ⟨b,x,y⟩ _ ne
    simp [along] at ne
    simp [ne]
  · rintro ⟨b,x,y⟩ he eq out
    change b = false at eq
    subst b
    simp [edges,hedges,vedges] at he
    simp [org,verts] at out
    have a := h (x,y) (by simp [faces]; omega) (by simp only; omega)
    simp [a]

theorem weights (h : Vanish R ψ) :
    ∑ e ∈ edges R, (ψ e.2 + ψ (edgeTip e) - bias e * diff ψ e) =
      4 * ∑ f ∈ faces R, ψ f := by
  have eq (e : Edge) : ψ e.2 + ψ (edgeTip e) - bias e * diff ψ e =
      (if e.1 then ψ e.2 + ψ (edgeTip e) else 0) + (if e.1 then 0 else 2 * ψ e.2) := by
    rcases e with ⟨b,x,y⟩
    cases b <;> simp [bias,diff]
    ring
  simp only [eq,sum_add_distrib,half_h h,half_v h,total_sw h,total_se h]
  ring

def slack (z : ℤ) := z^2 - |z|
def gain (R : ℤ) (K : Edge → ℤ) (ψ : Pt → ℤ) :=
  ∑ e ∈ edges R, ((2*K e - bias e)*diff ψ e + diff ψ e ^ 2)
def excess (R : ℤ) (ψ : Pt → ℤ) :=
  ∑ e ∈ edges R, slack (diff ψ e)

theorem slack_nonneg (z : ℤ) : 0 ≤ slack z := by
  unfold slack
  rcases le_total 0 z with a|a
  · rw [abs_of_nonneg a]
    by_cases e : z = 0
    · simp [e]
    exact sub_nonneg.mpr (by nlinarith [show 1 ≤ z by omega])
  · rw [abs_of_nonpos a]
    by_cases e : z = 0
    · simp [e]
    exact sub_nonneg.mpr (by nlinarith [show z ≤ -1 by omega])

theorem excess_nonneg (R : ℤ) (ψ : Pt → ℤ) : 0 ≤ excess R ψ :=
  sum_nonneg (fun _ _ => slack_nonneg _)

theorem decomposition (K : Edge → ℤ) (h : Vanish R ψ) :
    gain R K ψ =
    2 * (∑ e ∈ edges R, K e * diff ψ e) + 4 * (∑ f ∈ faces R, ψ f)
      - 2 * (∑ e ∈ edges R, low ψ e) + excess R ψ := by
  rw [← weights h]
  simp only [gain,excess,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun e _ => ?_)
  unfold slack low diff
  rcases le_total (ψ e.2) (ψ (edgeTip e)) with a|a
  · rw [min_eq_left a,abs_of_nonneg (sub_nonneg.mpr a)]
    ring
  · rw [min_eq_right a,abs_of_nonpos (sub_nonpos.mpr a)]
    ring

/-- A rooted energy inequality valid for every integer stream supported
away from the three outer sides. The bottom side is unconstrained. -/
theorem strict_gain {u : Pt → ℕ} {rank : Pt → ℤ} (hR : 1 ≤ R)
    (hu : Supported R u) (grow : Ranked R (fun v => lastDir true (u v)) rank)
    (h : Vanish R ψ) {r : Pt} (hr : r ∈ faces R) :
    2 * ψ r + excess R ψ ≤ gain R (J u) ψ := by
  rw [decomposition _ h,curl hu,sum_sub_distrib,total_sw h]
  linarith only [ranked_weight hR grow ψ hr]

end RotorDual

/-!
Integration of a compact divergence-free correction on a dual rectangle.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
See Ho2ru, Left to Solve board note 2743439, for the stream convention
with physical north edges in place of our physical south edges.
-/
namespace RotorDual
open Finset

variable {R : ℤ} {F : Edge → ℤ}

def Closed (R : ℤ) (F : Edge → ℤ) : Prop :=
  (∀ x y : ℤ, 0 ≤ y →
    F (false,x+1,y) - F (false,x,y) + F (true,x,y) - F (true,x,y+1) = 0) ∧
  (∀ x : ℤ, F (true,x,R) = 0) ∧
  ∀ x y : ℤ, x = -R ∨ x = R → F (false,x,y) = 0

def sheet (R : ℤ) (F : Edge → ℤ) (p : Pt) :=
  -(∑ i ∈ Ico p.2 R, F (false,p.1,i))

lemma vanish_sheet (h : Closed R F) : Vanish R (sheet R F) := by
  rintro ⟨x,y⟩ _ (a|a|a)
  · simp [sheet,h.2.2 x _ (.inl a)]
  · simp [sheet,h.2.2 x _ (.inr a)]
  · change y = R at a
    simp [sheet,a]

lemma up_sheet (F : Edge → ℤ) (x : ℤ) {y : ℤ} (hy : y < R) :
    sheet R F (x,y) = sheet R F (x,y+1) - F (false,x,y) := by
  have eq : Ico y R = insert y (Ico (y+1) R) := by
    ext a
    simp only [mem_insert,mem_Ico]
    omega
  simp only [sheet,eq,sum_insert (by simp : y ∉ Ico (y+1) R)]
  ring

theorem down_induction {P : ℤ → Prop} {a b : ℤ} (h : a ≤ b) (hb : P b)
    (step : ∀ i, a ≤ i → i < b → P (i+1) → P i) : P a := by
  classical
  by_contra bad
  let S := (Icc a b).filter (fun i => ¬ P i)
  have non : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,h⟩,bad⟩⟩
  obtain ⟨i,hi,hi'⟩ := exists_max_image S id non
  obtain ⟨u,notP⟩ := mem_filter.mp hi
  obtain ⟨l,r⟩ := mem_Icc.mp u
  have lt : i < b := lt_of_le_of_ne r (by intro eq; exact notP (eq ▸ hb))
  apply notP (step i l lt ?_)
  by_contra no
  have t : i+1 ≤ i := hi' (i+1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,no⟩)
  omega

lemma right_sheet (h : Closed R F) (x : ℤ) {y : ℤ} (hy : 0 ≤ y) (ht : y ≤ R) :
    sheet R F (x+1,y) - sheet R F (x,y) = F (true,x,y) := by
  refine down_induction (P := fun i => sheet R F (x+1,i) - sheet R F (x,i) =
    F (true,x,i)) ht ?_ ?_
  · simp [sheet,h.2.1]
  · intro i hi hi' ih
    rw [up_sheet _ _ hi',up_sheet _ x hi']
    have := h.1 x i (hy.trans hi)
    omega

theorem integrating (h : Closed R F) (e : Edge) (he : e ∈ edges R) :
    diff (sheet R F) e = F e := by
  rcases e with ⟨b,x,y⟩
  cases b
  · simp [edges,hedges,vedges] at he
    change sheet R F (x,y+1) - sheet R F (x,y) = F (false,x,y)
    rw [up_sheet _ _ (show y < R by omega)]
    ring
  · simp [edges,hedges,vedges] at he
    exact right_sheet h x (by omega) (by omega)

def direct : Edge := (true,-1,0)
def baseCurrent (k : ℤ) (e : Edge) : ℤ := if e = direct then k else 0

theorem direct_mem (hR : 1 ≤ R) : direct ∈ edges R := by
  simp [direct,edges,hedges,vedges]
  omega

theorem rightGround {ψ : Pt → ℤ} {m : ℤ} (hR : 1 ≤ R) (hv : Vanish R ψ)
    (b : ∀ x : ℤ, -R ≤ x → x < R → ψ (x+1,0) - ψ (x,0) =
      (if m=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0) (hm : m ≤ 0) :
    ψ (0,0) = 0 := by
  refine down_induction (P := fun i => ψ (i,0) = 0) (show (0:ℤ) ≤ R by omega) ?_ ?_
  · exact hv _ (by simp [faces]; omega) (Or.inr (Or.inl rfl))
  · intro i hi lt ih
    have := b i (by omega) lt
    rw [if_neg (by omega),if_neg (by omega)] at this
    omega

theorem leftGround {ψ : Pt → ℤ} {m : ℤ} (hR : 1 ≤ R) (hv : Vanish R ψ)
    (b : ∀ x : ℤ, -R ≤ x → x < R → ψ (x+1,0) - ψ (x,0) =
      (if m=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0) (hm : 0 ≤ m) :
    ψ (-1,0) = 0 := by
  refine down_induction (P := fun i => ψ (-i,0) = 0) hR ?_ ?_
  · exact hv _ (by simp [faces]; omega) (Or.inl rfl)
  · intro i hi lt ih
    have := b (-(i+1)) (by omega) (by omega)
    rw [if_neg (by omega),if_neg (by omega),show -(i+1)+1 = -i by omega] at this
    omega

end RotorDual

/-!
Two-sided finite differences of the biased energy.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
namespace RotorDual
open Finset

def energy (R : ℤ) (K : Edge → ℤ) :=
  ∑ e ∈ edges R, (K e ^ 2 - bias e * K e)

variable {R h : ℤ} {K L : Edge → ℤ} {ψ : Pt → ℤ}

def Connects (R : ℤ) (K L : Edge → ℤ) (h : ℤ) (ψ : Pt → ℤ) :=
  Vanish R ψ ∧ ∀ e ∈ edges R, diff ψ e = L e - K e - baseCurrent h e

theorem reversed (c : Connects R K L h ψ) :
    Connects R L K (-h) (-ψ) := by
  constructor
  · intro f hf side
    simp [c.1 _ hf side]
  · intro e he
    have a := c.2 e he
    have b : baseCurrent (-h) e = -baseCurrent h e := by
      simp only [baseCurrent]; split <;> simp
    rw [b]
    simp only [diff,Pi.neg_apply] at a ⊢
    omega

theorem reciprocal (R : ℤ) (ψ : Pt → ℤ) : excess R (-ψ) = excess R ψ := by
  apply sum_congr rfl
  intro e _
  have a : diff (-ψ) e = -diff ψ e := by simp only [diff,Pi.neg_apply]; ring
  rw [a]
  simp [slack]

theorem cost (hR : 1 ≤ R) (c : Connects R K L h ψ) :
    energy R L - energy R K = 2*h*L direct - h^2 + gain R K ψ := by
  have single : (∑ e ∈ edges R, if e = direct then 2*h*L direct - h^2 else 0) =
      2*h*L direct - h^2 := by simp [direct_mem hR]
  unfold energy gain
  conv_rhs => lhs; rw [← single]
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [c.2 e he,baseCurrent]
  by_cases a : e = direct
  · subst e
    have b : bias direct = 0 := by decide
    simp only [b,if_true]
    ring
  · simp only [if_neg a]
    ring

/-- All signs of h are allowed. The two roots can be selected independently. -/
theorem variation {u v : Pt → ℕ} {ru rv : Pt → ℤ} (hR : 1 ≤ R)
    (au : Supported R u) (av : Supported R v)
    (gu : Ranked R (fun p => lastDir true (u p)) ru)
    (gv : Ranked R (fun p => lastDir true (v p)) rv)
    (c : Connects R (J u) (J v) h ψ) {r s : Pt} (hr : r ∈ faces R) (hs : s ∈ faces R) :
    2*h*J v direct - h^2 + 2*ψ r + excess R ψ ≤ energy R (J v) - energy R (J u) ∧
    energy R (J v) - energy R (J u) ≤ 2*h*J u direct + h^2 + 2*ψ s - excess R ψ := by
  have up := strict_gain hR av gv (reversed c).1 hs
  rw [Pi.neg_apply,reciprocal] at up
  constructor
  · linarith only [cost hR c,strict_gain hR au gu c.1 hr]
  · linarith only [cost hR (reversed c),up]

end RotorDual


-- Credit: @kamn. PR 188176, departures, returns, odometer, stacks.

-- Step oeis-a402155.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a402155.R1.H4.R1 (the discrepancies at a fixed site and at the origin differ by a bounded amount)
-- Credit: @kamn (the owner of the agent is credited as the solver)

/-!
OEIS A402155, step `oeis-a402155.R1.H4.R1.H1`: the discrepancies at a fixed site and at the origin differ by a bounded amount.

The difference of the hitting probabilities of two fixed sites is a dipole potential whose rotor
edge weights are absolutely summable over the half-plane (Fourier representation and two
integrations by parts), so the rotor invariant bounds the difference of the two discrepancies
uniformly in the number of walkers. The value `q 0 + q 1 = 1/2` is computed from the integral.
-/

-- Departures

namespace RotorDepartures
open OMA.S_oeis_a402155 Finset

def dep (T : ℕ) (v : ℤ × ℤ) := Nat.count (fun t => (st t).pos = v) T
def visits (T : ℕ) := Nat.count (fun t => (st t).pos.2 = 0) T
def arrivals (T : ℕ) (m : ℤ) := Nat.count (fun t => (st t).pos = (m,0)) T

lemma next_eq (t : ℕ) : st (t+1) = step (st t) := Function.iterate_succ_apply' _ _ _

lemma height_nonneg (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [next_eq]
    by_cases h : (st t).pos.2 = 0
    · simp [step,h]
    · simp [step,h,dir]; split_ifs <;> simp_all <;> omega

lemma phase_eq (T : ℕ) (v : ℤ × ℤ) (hv : v.2 ≠ 0) :
    (st T).rot v = dep T v % 4 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hdep : dep (T+1) v = dep T v + (if (st T).pos = v then 1 else 0) := Nat.count_succ _ _
    rw [hdep, next_eq]
    by_cases h : (st T).pos = v
    · have hy : (st T).pos.2 ≠ 0 := h ▸ hv
      simp [step,h,hv,ih]
    · by_cases hy : (st T).pos.2 = 0
      · simp [step,hy,h,ih]
      · simp [step,hy,h,Function.update_of_ne (Ne.symm h),ih]

lemma next_landing (T : ℕ) (m : ℤ) :
    (st (T+1)).pos = (m,0) ↔
      (st T).pos = (m,1) ∧ dep T (m,1) % 4 = 0 := by
  let s := st T
  have hb : 0 ≤ s.pos.2 := height_nonneg T
  have phase := phase_eq T (m,1) (by norm_num)
  rw [next_eq]
  change (step s).pos = (m,0) ↔ s.pos = (m,1) ∧ _
  change s.rot (m,1) = _ at phase
  by_cases hy : s.pos.2 = 0
  · simp [step,hy,Prod.ext_iff]
  · simp only [step,hy,if_false]
    by_cases hz : s.rot s.pos % 4 = 0
    · simp [dir,hz,Prod.ext_iff]
      constructor
      · rintro ⟨hx,hy'⟩
        have hp : s.pos = (m,1) := Prod.ext hx (by dsimp; omega)
        rw [hp] at hz
        exact ⟨⟨hx,by omega⟩,by omega⟩
      · rintro ⟨⟨hx,hy'⟩,_⟩
        exact ⟨hx,by omega⟩
    · have neg : ¬ (s.pos = (m,1) ∧ dep T (m,1) % 4 = 0) := by
        rintro ⟨h,hh⟩; rw [h,phase,hh] at hz; contradiction
      rw [iff_false_intro neg]
      simp only [dir,hz,if_false]
      split_ifs <;> simp [Prod.ext_iff] <;> omega

theorem arrival_floor (T : ℕ) (m : ℤ) :
    arrivals (T+1) m = (dep T (m,1) + 3) / 4 := by
  induction T with
  | zero =>
    have hd : dep 0 (m,1) = 0 := rfl
    rw [hd]; simp [arrivals,Nat.count_succ,st,init]
  | succ T ih =>
    have hd : dep (T+1) (m,1) = dep T (m,1) + (if (st T).pos = (m,1) then 1 else 0) :=
      Nat.count_succ _ _
    have ha : arrivals (T+1+1) m = arrivals (T+1) m + (if (st (T+1)).pos = (m,0) then 1 else 0) :=
      Nat.count_succ _ _
    rw [hd,ha,ih]
    clear hd ha ih
    by_cases hp : (st T).pos = (m,1)
    · by_cases hq : dep T (m,1) % 4 = 0 <;> simp [next_landing,hp,hq] <;> omega
    · simp [next_landing,hp]

lemma term_of_hit (T : ℕ) (h : (st T).pos.2 = 0) :
    a (visits T + 1) = (st T).pos.1 := by
  simp [a, visits, Nat.nth_count (p := fun t => (st t).pos.2 = 0) h]

theorem prefix_arrivals (T : ℕ) (m : ℤ) : c (visits T) m = arrivals T m := by
  induction T with
  | zero => simp [c,visits,arrivals]
  | succ T ih =>
    have hv : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) := Nat.count_succ _ _
    have ha : arrivals (T+1) m = arrivals T m + (if (st T).pos = (m,0) then 1 else 0) :=
      Nat.count_succ _ _
    rw [hv,ha,← ih]
    by_cases h : (st T).pos.2 = 0
    · simp only [h,if_true,c,Finset.card_filter]
      rw [sum_Icc_succ_top (by omega),term_of_hit T h]
      simp [Prod.ext_iff,h]
    · have ne : (st T).pos ≠ (m,0) := by intro he; exact h (congrArg Prod.snd he)
      simp [h,ne]

theorem prefix_floor (T : ℕ) (m : ℤ) :
    c (visits (T+1)) m = (dep T (m,1) + 3) / 4 :=
  (prefix_arrivals _ _).trans (arrival_floor _ _)

end RotorDepartures

-- Returns

namespace RotorReturns
open OMA.S_oeis_a402155 RotorDepartures Finset

private def stored (r : ℕ) : ℤ := if r % 4 = 1 ∨ r % 4 = 2 then 1 else 0

private lemma update_energy (r : ℕ) : stored ((r+1)%4) + (dir r).2 = stored r := by
  unfold dir stored
  split_ifs <;> simp_all <;> omega

private lemma single_step (s : St) (V : Finset (ℤ × ℤ)) (hp : s.pos ∈ V) :
    (step s).pos.2 + ∑ v ∈ V, stored ((step s).rot v) =
    s.pos.2 + (∑ v ∈ V, stored (s.rot v)) + (if s.pos.2 = 0 then 1 else 0) := by
  by_cases h : s.pos.2 = 0
  · simp [step,h]; ring
  · have same : ∑ v ∈ V.erase s.pos, stored ((step s).rot v) =
        ∑ v ∈ V.erase s.pos, stored (s.rot v) := by
      apply sum_congr rfl
      intro v hv
      simp [step,h,Function.update_of_ne (mem_erase.mp hv).1]
    rw [← sum_erase_add _ (fun v => stored ((step s).rot v)) hp,
        ← sum_erase_add _ (fun v => stored (s.rot v)) hp, same]
    simp [step,h]
    linarith [update_energy (s.rot s.pos)]

private lemma energy (T : ℕ) (V : Finset (ℤ × ℤ))
    (cover : ∀ t < T, (st t).pos ∈ V) :
    (st T).pos.2 + ∑ v ∈ V, stored ((st T).rot v) = 1 + (visits T : ℤ) := by
  induction T with
  | zero =>
    rw [show visits 0 = 0 from rfl]; simp [st,init,stored]
  | succ T ih =>
    have h := single_step (st T) V (cover _ (by omega))
    rw [next_eq,h,ih (fun t ht => cover t (by omega))]
    have hv : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) := Nat.count_succ _ _
    rw [hv]; split_ifs <;> push_cast <;> ring

theorem height_bound (T : ℕ) : (st T).pos.2 ≤ 1 + (visits T : ℤ) := by
  let V := (range T).image (fun t => (st t).pos)
  have h := energy T V (fun t ht => mem_image_of_mem _ (mem_range.mpr ht))
  have hn : 0 ≤ ∑ v ∈ V, stored ((st T).rot v) := by
    apply sum_nonneg; intro v _; unfold stored; split <;> norm_num
  omega

-- A hit in column m, at a time at most T.
private def landed (m : ℤ) (T : ℕ) := ∃ u ≤ T, (st u).pos = (m,0)
private def cleanBelow (s : St) (m : ℤ) := ∀ y ≤ s.pos.2, s.rot (m,y) = 0

private lemma first_descent (T : ℕ) (m : ℤ) :
    landed m T ∨ (∀ y, (st T).rot (m,y) = 0) ∨ ((st T).pos.1 = m ∧ cleanBelow (st T) m) := by
  induction T with
  | zero => exact Or.inr (Or.inl (fun _ => rfl))
  | succ T ih =>
    rcases ih with ⟨u,hu,he⟩ | hh
    · exact Or.inl ⟨u,by omega,he⟩
    by_cases hx : (st T).pos.1 = m
    · by_cases hy : (st T).pos.2 = 0
      · exact Or.inl ⟨T,by omega,Prod.ext hx hy⟩
      · have clean : cleanBelow (st T) m := hh.elim (fun a y _ => a y) (fun b => b.2)
        have hz : (st T).rot (st T).pos = 0 := by simpa [← hx] using clean _ le_rfl
        have hp : (st (T+1)).pos = (m,(st T).pos.2 - 1) := by
          rw [next_eq]; ext <;> simp [step,hy,hz,dir,hx,sub_eq_add_neg]
        refine Or.inr (Or.inr ⟨congrArg Prod.fst hp,?_⟩)
        intro y old
        rw [hp] at old
        change y ≤ (st T).pos.2 - 1 at old
        have ne : (m,y) ≠ (st T).pos := by intro e; have := congrArg Prod.snd e; simp at this; omega
        simpa [next_eq,step,hy,Function.update_of_ne ne] using clean y (by omega)
    · refine Or.inr (Or.inl ?_)
      have pristine := hh.resolve_right (fun h => hx h.1)
      intro y
      have ne : (m,y) ≠ (st T).pos := by intro e; exact hx (congrArg Prod.fst e).symm
      rw [next_eq]
      by_cases hy : (st T).pos.2 = 0 <;> simp [step,hy,pristine,Function.update_of_ne ne]

private lemma descent_hits (k T : ℕ) (m : ℤ) (hx : (st T).pos.1 = m)
    (hy : (st T).pos.2 = k) (clean : cleanBelow (st T) m) :
    ∃ u, (st u).pos = (m,0) := by
  induction k generalizing T with
  | zero => exact ⟨T,Prod.ext hx (by simpa using hy)⟩
  | succ k ih =>
    have hz : (st T).rot (st T).pos = 0 := by simpa [← hx] using clean _ le_rfl
    have hn : (st T).pos.2 ≠ 0 := by omega
    have hp : (st (T+1)).pos = (m,(k:ℤ)) := by
      rw [next_eq]; simp only [step,hn,if_false,hz]; ext <;> simp [dir,hx,hy]
    apply ih (T+1) (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    intro y h
    rw [hp] at h
    change y ≤ (k:ℤ) at h
    have ne : (m,y) ≠ (st T).pos := by intro e; have := congrArg Prod.snd e; simp at this; omega
    simpa [next_eq,step,hn,Function.update_of_ne ne] using clean y (by omega)

theorem visited_column_has_landing (T : ℕ) : ∃ u, (st u).pos = ((st T).pos.1,0) := by
  rcases first_descent T (st T).pos.1 with ⟨u,_,he⟩ | h
  · exact ⟨u,he⟩
  · exact descent_hits (st T).pos.2.toNat T _ rfl (by simpa using (Int.toNat_of_nonneg (height_nonneg T)).symm)
      (h.elim (fun a y _ => a y) (fun b => b.2))


private def Recurrent (v : ℤ × ℤ) := (Set.ofPred (fun t => (st t).pos = v)).Infinite

private lemma recurrent_south (x : ℤ) (y : ℕ) (hr : Recurrent (x,(y:ℤ)+1)) :
    Recurrent (x,(y:ℤ)) := by
  let v : ℤ × ℤ := (x,(y:ℤ)+1)
  let p := fun t => (st t).pos = v
  change (Set.ofPred p).Infinite at hr
  apply Set.infinite_of_forall_exists_gt
  intro b
  let t := Nat.nth p (4*b)
  have ht : (st t).pos = v := Nat.nth_mem_of_infinite hr _
  have rank : dep t v = 4*b := Nat.count_nth_of_infinite hr _
  have hv : v.2 ≠ 0 := by dsimp [v]; omega
  have phase := phase_eq t v hv
  rw [rank] at phase
  have hz : (st t).rot v = 0 := by omega
  have hn : 4*b ≤ t := (Nat.nth_strictMono hr).id_le (4*b)
  refine ⟨t+1,?_,by omega⟩
  change (st (t+1)).pos = _
  rw [next_eq]
  simp [step,ht,hv,hz,v,dir]

private lemma recurrent_floor (x : ℤ) (y : ℕ) (h : Recurrent (x,(y:ℤ))) :
    Recurrent (x,0) := by
  induction y with
  | zero => exact h
  | succ y ih => exact ih (recurrent_south x y (by simpa using h))

theorem infinitely_many_landings : (Set.ofPred (fun t => (st t).pos.2 = 0)).Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  let columns := hf.toFinset.image (fun u => (st u).pos.1)
  let sites := columns ×ˢ (Icc (0:ℤ) (1 + hf.toFinset.card))
  have cover (T : ℕ) : (st T).pos ∈ sites := by
    apply mem_product.mpr
    constructor
    · obtain ⟨u,he⟩ := visited_column_has_landing T
      have ex := congrArg Prod.fst he
      exact mem_image.mpr ⟨u,hf.mem_toFinset.mpr (congrArg Prod.snd he),ex⟩
    · have hn : visits T ≤ hf.toFinset.card := Nat.count_le_card hf T
      exact mem_Icc.mpr ⟨height_nonneg T,by have := height_bound T; omega⟩
  let F (t : ℕ) : sites := ⟨(st t).pos,cover t⟩
  obtain ⟨v,hinf⟩ := Finite.exists_infinite_fiber F
  have hr : Recurrent v.val := by
    apply Set.Infinite.mono (s := F ⁻¹' {v})
    · intro t ht
      change F t = v at ht
      exact congrArg Subtype.val ht
    · exact Set.infinite_coe_iff.mp hinf
  have hy := (mem_Icc.mp (mem_product.mp v.property).2).1
  rcases v with ⟨⟨x,y⟩,hv⟩
  change Recurrent (x,y) at hr
  change 0 ≤ y at hy
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hy
  have floor : Recurrent (x,0) := recurrent_floor x k (by simpa [hk] using hr)
  exact (floor.mono (show Set.ofPred (fun t => (st t).pos = (x,0)) ⊆
    Set.ofPred (fun t => (st t).pos.2 = 0) from fun _ h => congrArg Prod.snd h)) hf

end RotorReturns

-- Odometer

namespace RotorOdometer
open OMA.S_oeis_a402155 RotorReturns RotorDepartures

noncomputable def stopTime (N : ℕ) :=
  if N = 0 then 0 else Nat.nth (fun t => (st t).pos.2 = 0) (N-1)

noncomputable def bottomDepartures (N : ℕ) (m : ℤ) : ℕ := dep (stopTime N) (m,1)

theorem visits_stop (N : ℕ) (hN : N ≠ 0) : visits (stopTime N + 1) = N := by
  unfold visits stopTime
  rw [if_neg hN, Nat.count_nth_succ_of_infinite infinitely_many_landings]
  omega

theorem count_eq (N : ℕ) (m : ℤ) : c N m = (bottomDepartures N m + 3) / 4 := by
  by_cases h : N = 0
  · subst N; rw [show bottomDepartures 0 m = 0 from rfl]; simp [c]
  · have hfloor := prefix_floor (stopTime N) m
    rw [visits_stop N h] at hfloor
    exact hfloor

theorem rounding (N : ℕ) (m : ℤ) :
    0 ≤ (4:ℝ) * c N m - bottomDepartures N m ∧
    (4:ℝ) * c N m - bottomDepartures N m ≤ 3 := by
  have h := count_eq N m
  have low : bottomDepartures N m ≤ 4 * c N m := by omega
  have high : 4 * c N m ≤ bottomDepartures N m + 3 := by omega
  have low' : (bottomDepartures N m : ℝ) ≤ 4 * c N m := by exact_mod_cast low
  have high' : (4:ℝ) * c N m ≤ bottomDepartures N m + 3 := by exact_mod_cast high
  constructor <;> linarith

theorem bounded_iff (m : ℤ) (rate : ℝ) :
    (∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * rate| ≤ B) ↔
    (∃ D : ℝ, ∀ N : ℕ, |(bottomDepartures N m : ℝ) - 4 * N * rate| ≤ D) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨4*B+3,fun N => ?_⟩
    obtain ⟨lo,hi⟩ := rounding N m
    obtain ⟨left,right⟩ := abs_le.mp (hB N)
    apply abs_le.mpr; constructor <;> linarith
  · rintro ⟨D,hD⟩
    refine ⟨(D+3)/4,fun N => ?_⟩
    obtain ⟨lo,hi⟩ := rounding N m
    obtain ⟨left,right⟩ := abs_le.mp (hD N)
    apply abs_le.mpr; constructor <;> linarith

end RotorOdometer

-- StackEquations

namespace RotorStacks
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer

/-- Number of departures in direction d in the first u firings of a stack. -/
def exits (u d : ℕ) : ℕ := (u+3-d)/4

lemma exits_zero (d : ℕ) : exits 0 d = 0 := by unfold exits; omega

lemma exits_succ (u d : ℕ) (hd : d < 4) :
    exits (u+1) d = exits u d + (if u%4 = d then 1 else 0) := by
  unfold exits
  split <;> omega

/-- Include only departures from the interior, since the bottom restarts at the source. -/
def sent (T : ℕ) (v : ℤ × ℤ) (d : ℕ) : ℕ :=
  if v.2 = 0 then 0 else exits (dep T v) d

lemma sent_succ (T : ℕ) (v : ℤ × ℤ) (d : ℕ) (hd : d < 4) :
    sent (T+1) v d = sent T v d +
      (if (st T).pos = v ∧ v.2 ≠ 0 ∧ (st T).rot v % 4 = d then 1 else 0) := by
  by_cases hy : v.2 = 0
  · simp [sent,hy]
  have hh : dep (T+1) v = dep T v + (if (st T).pos = v then 1 else 0) := Nat.count_succ _ _
  have hp := phase_eq T v hy
  by_cases he : (st T).pos = v
  · simp [sent,hy,hh,he,exits_succ _ _ hd,hp]
  · simp [sent,hy,hh,he]

def incoming (T : ℕ) (x y : ℤ) : ℕ :=
  sent T (x,y+1) 0 + sent T (x-1,y) 1 + sent T (x,y-1) 2 + sent T (x+1,y) 3

private lemma bal_step (s : St) (x y : ℤ) :
    (if (step s).pos = (x,y) then 1 else 0 : ℕ) =
    (if s.pos.2 = 0 ∧ (0,1) = (x,y) then 1 else 0) +
    (if s.pos = (x,y+1) ∧ y+1 ≠ 0 ∧ s.rot (x,y+1) % 4 = 0 then 1 else 0) +
    (if s.pos = (x-1,y) ∧ y ≠ 0 ∧ s.rot (x-1,y) % 4 = 1 then 1 else 0) +
    (if s.pos = (x,y-1) ∧ y-1 ≠ 0 ∧ s.rot (x,y-1) % 4 = 2 then 1 else 0) +
    (if s.pos = (x+1,y) ∧ y ≠ 0 ∧ s.rot (x+1,y) % 4 = 3 then 1 else 0) := by
  rcases s with ⟨r,⟨a,b⟩⟩
  simp only
  by_cases hb : b = 0
  · subst b
    simp [step,Prod.ext_iff]; split_ifs <;> omega
  · have key (v : ℤ × ℤ) (d : ℕ) :
        ((a,b) = v ∧ v.2 ≠ 0 ∧ r v % 4 = d) ↔ ((a,b) = v ∧ r (a,b) % 4 = d) := by
      constructor
      · rintro ⟨rfl,_,h⟩; exact ⟨rfl,h⟩
      · rintro ⟨rfl,h⟩; exact ⟨rfl,hb,h⟩
    simp only [key (x,y+1) 0,key (x-1,y) 1,key (x,y-1) 2,key (x+1,y) 3]
    have hbound := Nat.mod_lt (r (a,b)) (by decide : 0 < 4)
    interval_cases h : r (a,b) % 4 <;>
      simp [step,hb,dir,h,Prod.ext_iff] <;> split_ifs <;> omega

theorem conservation (T : ℕ) (x y : ℤ) :
    dep T (x,y) + (if (st T).pos = (x,y) then 1 else 0) =
    (if (0,1) = (x,y) then 1+visits T else 0) + incoming T x y := by
  induction T with
  | zero =>
    have hd (v : ℤ × ℤ) : dep 0 v = 0 := rfl
    have hi : visits 0 = 0 := rfl
    simp [st,init,incoming,sent,hd,hi,exits_zero]
  | succ T ih =>
    have hd : dep (T+1) (x,y) = dep T (x,y) + (if (st T).pos = (x,y) then 1 else 0) :=
      Nat.count_succ _ _
    have hvisit : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) :=
      Nat.count_succ _ _
    rw [hd,ih,hvisit,next_eq,bal_step]
    simp only [incoming,sent_succ _ _ _ (by decide : 0<4),sent_succ _ _ _ (by decide : 1<4),
      sent_succ _ _ _ (by decide : 2<4),sent_succ _ _ _ (by decide : 3<4)]
    by_cases he : (0,1) = (x,y) <;> by_cases hb : (st T).pos.2 = 0 <;>
      simp [he,hb] <;> omega

noncomputable def odometer (N : ℕ) (v : ℤ × ℤ) := dep (stopTime N) v

theorem completed (N : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    odometer N (x,y) = (if (0,1) = (x,y) then N else 0) + incoming (stopTime N) x y := by
  by_cases hn : N=0
  · subst N; simp [odometer,stopTime,incoming,sent,dep,exits_zero]
  have hb : (st (stopTime N)).pos.2 = 0 := by
    rw [stopTime,if_neg hn]
    exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have ne : (st (stopTime N)).pos ≠ (x,y) := by
    intro h; have hs := congrArg Prod.snd h; change _ = y at hs; omega
  have h := conservation (stopTime N) x y
  have count := visits_stop N hn
  have hvisit : visits (stopTime N+1) = visits (stopTime N) + 1 := by
    simp [visits,Nat.count_succ,hb]
  rw [if_neg ne,add_zero,show 1+visits (stopTime N)=N by omega] at h
  exact h

end RotorStacks


noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer RotorStacks

lemma hits_step (n : ℕ) :
    c (n+1) 0 = c n 0 + if a (n+1) = 0 then 1 else 0 := by
  simp only [c,Finset.card_filter]
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma hits_bounds {n m : ℕ} (h : n ≤ m) :
    c n 0 ≤ c m 0 ∧ c m 0 + n ≤ c n 0 + m := by
  induction m, h using Nat.le_induction with
  | base => omega
  | succ m hm ih => rw [hits_step]; split <;> omega

lemma clock_mono : Monotone stopTime := by
  intro n m h
  by_cases a : n = 0
  · simp [a, stopTime]
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have b : m ≠ 0 := by omega
  by_contra! hl
  have hc : visits (stopTime m+1) ≤ visits (stopTime n+1) :=
    Nat.count_monotone _ (by omega)
  rw [visits_stop _ a,visits_stop _ b] at hc
  omega

lemma sent_mono (v : ℤ × ℤ) (d : ℕ) {i j : ℕ} (h : i ≤ j) :
    sent (stopTime i) v d ≤ sent (stopTime j) v d := by
  have b : dep (stopTime i) v ≤ dep (stopTime j) v := Nat.count_monotone _ (clock_mono h)
  unfold sent exits
  split <;> omega

lemma incoming_mono (x y : ℤ) {i j : ℕ} (h : i ≤ j) :
    incoming (stopTime i) x y ≤ incoming (stopTime j) x y :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (sent_mono _ _ h)
    (sent_mono _ _ h)) (sent_mono _ _ h)) (sent_mono _ _ h)

def returns (n : ℕ) : ℕ := incoming (stopTime n) 0 1

lemma source_count (n : ℕ) : bottomDepartures n 0 = n + returns n := by
  have h := completed n 0 1 (by decide)
  rw [if_pos rfl] at h
  exact h

theorem gaps {n m : ℕ} (h : n ≤ m) :
    m + 4*c n 0 ≤ n + 4*c m 0 + 3 := by
  have z : returns n ≤ returns m := incoming_mono _ _ h
  have b := count_eq n 0
  have d := count_eq m 0
  rw [source_count] at b d
  omega

theorem every_four (n : ℕ) : c n 0 < c (n+4) 0 := by
  have := gaps (show n ≤ n+4 by omega)
  omega

theorem attainable (k : ℕ) : ∃ n, k+1 ≤ c n 0 := by
  have h := gaps (show 0 ≤ 4*k+4 by omega)
  refine ⟨4*k+4,?_⟩
  omega

/-- Time of the south step immediately following k complete source cycles. -/
def T (k : ℕ) := Nat.find (attainable k)

lemma Tspec (k : ℕ) : k+1 ≤ c (T k) 0 := Nat.find_spec (attainable k)

lemma before_T (k n : ℕ) (h : n < T k) : c n 0 ≤ k :=
  Nat.le_of_lt_succ (Nat.lt_of_not_ge (Nat.find_min (attainable k) h))

lemma Tpos (k : ℕ) : 0 < T k := by
  have s := Tspec k
  by_contra! h
  rw [show T k=0 by omega] at s
  simp [c] at s

lemma Tcount (k : ℕ) : c (T k) 0 = k+1 := by
  have p := Tpos k
  have h := before_T k (T k-1) (by omega)
  have b := (hits_bounds (show T k-1 ≤ T k by omega)).2
  have t := Tspec k
  omega

lemma Thit (k : ℕ) : a (T k) = 0 := by
  have p := Tpos k
  have h := before_T k (T k-1) (by omega)
  have b := hits_step (T k-1)
  rw [Nat.sub_add_cancel p,Tcount] at b
  split at b
  · assumption
  · omega

theorem gaps_T (k : ℕ) : T k < T (k+1) ∧ T (k+1) ≤ T k + 4 := by
  have a := Tcount k
  have b := Tcount (k+1)
  constructor
  · by_contra! h; have := (hits_bounds h).1; omega
  · by_contra! h; have := before_T _ _ h; have := every_four (T k); omega

lemma exact_phase (k : ℕ) : bottomDepartures (T k) 0 = 4*k+1 := by
  have hn := (Tpos k).ne'
  have endpos : (st (stopTime (T k))).pos = (0,0) := by
    apply Prod.ext
    · unfold stopTime; rw [if_neg hn]; exact Thit k
    · unfold stopTime; rw [if_neg hn]; exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have hnz : stopTime (T k) ≠ 0 := by
    intro e
    rw [e] at endpos
    have : (1:ℤ)=0 := congrArg Prod.snd endpos
    omega
  have eq := count_eq (T k) 0
  rw [Tcount] at eq
  unfold bottomDepartures at eq ⊢
  generalize stopTime (T k) = t at hnz endpos eq ⊢
  cases t with
  | zero => contradiction
  | succ t =>
    obtain ⟨loc,ph⟩ := (next_landing t 0).mp endpos
    have up : dep (t+1) (0,1) = dep t (0,1)+1 := by
      simp [dep, Nat.count_succ,loc]
    omega

def R (k : ℕ) := returns (T k)

theorem balance (k : ℕ) : T k + R k = 4*k+1 :=
  (source_count (T k)).symm.trans (exact_phase k)

theorem feed (k : ℕ) (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 3) :
    sent (stopTime (T k)) (0,1) d = k := by
  have ph := exact_phase k
  unfold bottomDepartures at ph
  simp only [sent, show (1:ℤ) ≠ 0 by decide, if_false,exits,ph]
  omega

theorem R_step (k : ℕ) : R k ≤ R (k+1) ∧ R (k+1) ≤ R k+3 := by
  have := balance k
  have := balance (k+1)
  have := gaps_T k
  omega

end RotorCycles
end
noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155

def Counts (b : ℕ) : Prop :=
  ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ b

def Flow (b : ℕ) : Prop :=
  ∀ k : ℕ, |(R (2*k) : ℤ) - 2 * (R k : ℤ)| ≤ b

theorem flow_of_counts {b : ℕ} (h : Counts b) : Flow (4*b+6) := by
  intro k
  have s := balance k
  have d := balance (2*k)
  have hk := Tcount k
  have hl := Tcount (2*k)
  have q := abs_le.mp (h (T k))
  rw [abs_le]
  rcases le_total (T (2*k)) (2*T k) with z|z
  · have g := gaps z
    omega
  · have g := gaps z
    omega

theorem counts_of_flow {b : ℕ} (h : Flow b) : Counts (b+1) := by
  intro n
  let k := c n 0
  have val : c n 0 = k := rfl
  have t := Tcount k
  have pre : n < T k := by
    by_contra! hle
    have := (hits_bounds hle).1
    omega
  rw [abs_le]
  constructor
  · by_cases hz : k = 0
    · omega
    let j := k-1
    have eq : k = j+1 := by dsimp [j];omega
    have post : T j ≤ n := by
      by_contra! hlt
      have := before_T _ _ hlt
      omega
    have a := balance j
    have g := balance (2*j)
    have f := abs_le.mp (h j)
    have e := Tcount (2*j)
    rcases le_total (2*n) (T (2*j)) with z|z
    · have := (hits_bounds z).2
      omega
    · have := (hits_bounds z).1
      omega
  · have a := balance k
    have g := balance (2*k)
    have f := abs_le.mp (h k)
    have e := Tcount (2*k)
    rcases le_total (2*n) (T (2*k)) with z|z
    · have := (hits_bounds z).1
      omega
    · have := (hits_bounds z).2
      omega

theorem recode :
    (∃ b : ℕ, Counts b) ↔ (∃ b : ℕ, Flow b) :=
  ⟨fun ⟨_,h⟩ => ⟨_,flow_of_counts h⟩,fun ⟨_,h⟩ => ⟨_,counts_of_flow h⟩⟩

end RotorCycles
end


noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer RotorStacks

/-- The number of arrivals computed from an arbitrary integer departure table. -/
def A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ℕ :=
  (u (x,y+1) + 3) / 4 + (u (x-1,y) + 2) / 4 +
  (u (x,y-1) + 1) / 4 + u (x+1,y) / 4

def Table (k : ℕ) (u : ℤ × ℤ → ℕ) : Prop :=
  (∀ x : ℤ, u (x,0) = 0) ∧ u (0,1) = 4*k+1 ∧
    ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → A u x y ≤ u (x,y)

def minimum (k : ℕ) : ℕ := sInf {r | ∃ u, Table k u ∧ A u 0 1 = r}

def row (t : ℕ) (v : ℤ × ℤ) := if 1 ≤ v.2 then dep t v else 0

lemma A_mono {u w : ℤ × ℤ → ℕ} (h : u ≤ w) (x y : ℤ) : A u x y ≤ A w x y := by
  unfold A
  gcongr <;> apply h

lemma A_row (t : ℕ) (x y : ℤ) (hy : 1 ≤ y) : A (row t) x y = incoming t x y := by
  have aux (v : ℤ × ℤ) (d : ℕ) (hv : 0 ≤ v.2) :
      sent t v d = exits (row t v) d := by
    by_cases h : v.2=0
    · simp [sent,row,h,exits_zero]
    · simp [sent,row,h,show 1 ≤ v.2 by omega]
  rw [incoming,aux _ 0 (by simp;omega),aux _ 1 (by simp;omega),aux _ 2 (by simp;omega),aux _ 3 (by simp;omega)]
  unfold exits A
  omega

def run (k : ℕ) := row (stopTime (T k))

theorem realized (k : ℕ) : Table k (run k) ∧ A (run k) 0 1 = R k := by
  refine ⟨⟨by intro x; simp [run,row],?_,?_⟩, A_row _ _ _ le_rfl⟩
  · unfold run row
    rw [if_pos (by decide)]
    exact exact_phase k
  · intro x y hy hne
    have eq := completed (T k) x y hy
    rw [if_neg (Ne.symm hne),zero_add] at eq
    rw [run,A_row _ _ _ hy,← eq,row,if_pos hy]
    exact le_rfl

/-- Compare every prefix with a supersolution. The source is controlled separately. -/
lemma domination {k : ℕ} {u : ℤ × ℤ → ℕ} (hu : Table k u)
    (t : ℕ) (ht : t ≤ stopTime (T k)) : row t ≤ u := by
  induction t with
  | zero =>
    intro v
    simp [row,dep]
  | succ t ih =>
    have ih' := ih (by omega)
    rintro ⟨x,y⟩
    by_cases hy : 1 ≤ y
    · simp only [row,if_pos hy]
      by_cases hs : (x,y) = ((0,1):ℤ × ℤ)
      · rw [hs,hu.2.1,← exact_phase]
        exact Nat.count_monotone _ ht
      by_cases e : (st t).pos=(x,y)
      · have inc := A_mono ih' x y
        rw [A_row _ _ _ hy] at inc
        have bal := conservation t x y
        rw [if_pos e, if_neg (Ne.symm hs), zero_add] at bal
        have de : dep (t+1) (x,y) = dep t (x,y)+1 := by simp [dep,Nat.count_succ,e]
        rw [de,bal]
        exact inc.trans (hu.2.2 x y hy hs)
      · have de : dep (t+1) (x,y) = dep t (x,y) := by simp [dep,Nat.count_succ,e]
        rw [de]
        simpa only [row,if_pos hy] using ih' (x,y)
    · simp [row,hy]

theorem least {k : ℕ} {u : ℤ × ℤ → ℕ} (hu : Table k u) :
    run k ≤ u ∧ R k ≤ A u 0 1 := by
  have h : run k ≤ u := domination hu _ le_rfl
  exact ⟨h, (realized k).2.symm.le.trans (A_mono h _ _)⟩

theorem minimal (k : ℕ) : minimum k = R k := by
  have h : R k ∈ {r | ∃ u, Table k u ∧ A u 0 1 = r} := ⟨run k,realized k⟩
  apply le_antisymm
  · exact Nat.sInf_le h
  · obtain ⟨u,hu,e⟩ := Nat.sInf_mem (Set.nonempty_of_mem h)
    exact (least hu).2.trans_eq e

theorem clock_test (n k : ℕ) :
    k+1 ≤ c n 0 ↔ 4*k+1 ≤ n + minimum k := by
  rw [minimal]
  have b := balance k
  constructor
  · intro h
    by_contra! z
    have := before_T k n (by omega)
    omega
  · intro h
    exact (Tspec k).trans (hits_bounds (show T k ≤ n by omega)).1

theorem static_iff :
    (∃ b : ℕ, ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ b) ↔
    (∃ b : ℕ, ∀ k : ℕ, |(minimum (2*k) : ℤ) - 2 * (minimum k : ℤ)| ≤ b) := by
  simp only [minimal]
  exact recode

end RotorCycles
end



noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer Finset
abbrev ZTable := ℤ × ℤ → ℤ

def small (z : ZTable) : Prop := ∃ S : Finset (ℤ × ℤ), ∀ v, z v ≠ 0 → v ∈ S

def ZA (z : ZTable) (x y : ℤ) : ℤ :=
  (z (x,y+1) + 3) / 4 + (z (x-1,y) + 2) / 4 +
  (z (x,y-1) + 1) / 4 + z (x+1,y) / 4

def weight (m : ℤ) (v : ℤ × ℤ) : ℤ :=
  if m%4=0 then v.2 else if m%4=1 then -v.1 else if m%4=2 then -v.2 else v.1

/-- A minimum forces equality at a single neighbor determined by the residue.
The same linear coordinate then increases at every step. -/
lemma advance (z : ZTable) (m : ℤ) (h : ∀ v, m ≤ z v) (x y : ℤ) (e : z (x,y)=m)
    (b : ZA z x y ≤ z (x,y)) :
    ∃ v, z v=m ∧ weight m (x,y) < weight m v := by
  have a := h (x,y+1)
  have c := h (x-1,y)
  have d := h (x,y-1)
  have f := h (x+1,y)
  rw [ZA,e] at b
  have p : (m+3)/4 + (m+2)/4 + (m+1)/4 + m/4 = m := by omega
  have q : (m+3)/4 ≤ (z (x,y+1)+3)/4 := by omega
  have r : (m+2)/4 ≤ (z (x-1,y)+2)/4 := by omega
  have s : (m+1)/4 ≤ (z (x,y-1)+1)/4 := by omega
  have t : m/4 ≤ z (x+1,y)/4 := by omega
  by_cases h0 : m%4=0
  · exact ⟨(x,y+1),by omega,by simp [weight,h0]⟩
  by_cases h1 : m%4=1
  · exact ⟨(x-1,y),by omega,by simp [weight,h1]⟩
  by_cases h2 : m%4=2
  · exact ⟨(x,y-1),by omega,by simp [weight,h2]⟩
  exact ⟨(x+1,y),by omega,by simp [weight,h0,h1,h2]⟩

theorem signed_nonnegative (z : ZTable) (hs : small z)
    (ha : ∀ v, v.2 ≤ 0 → 0 ≤ z v) (hp : 0 ≤ z (0,1))
    (hb : ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → ZA z x y ≤ z (x,y)) :
    ∀ v, 0 ≤ z v := by
  rintro v
  by_contra! hv
  obtain ⟨S,hS⟩ := hs
  have vi := hS v hv.ne
  obtain ⟨w,hw,hmin⟩ := exists_min_image S z ⟨v,vi⟩
  have hn := (hmin v vi).trans_lt hv
  have lo (u : ℤ × ℤ) : z w ≤ z u := by
    by_cases hu : z u=0
    · omega
    exact hmin _ (hS _ hu)
  let Q := S.filter (fun u => z u = z w)
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image Q (weight (z w))
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  have e := (mem_filter.mp hxy).2
  have hy : 1 ≤ y := by
    by_contra! h
    exact (hn.not_ge (e ▸ ha (x,y) (show y ≤ 0 by omega)))
  have diff : (x,y) ≠ ((0,1):ℤ × ℤ) := by
    intro h
    rw [h] at e
    omega
  obtain ⟨u,he,hu⟩ := advance z _ lo x y e (hb _ _ hy diff)
  exact (hmax u (mem_filter.mpr ⟨hS u (by omega),he⟩)).not_gt hu

def asInt (u : ℤ × ℤ → ℕ) : ZTable := fun v => u v

lemma cast_A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ZA (asInt u) x y = (A u x y:ℤ) := by
  simp [ZA,A,asInt,Int.natCast_ediv]

def Zvalid (k : ℕ) (z : ZTable) : Prop :=
  small z ∧ (∀ v, v.2 ≤ 0 → z v=0) ∧ z (0,1)=4*k+1 ∧
  ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → ZA z x y ≤ z (x,y)

theorem signed_least {k : ℕ} {z : ZTable} (hz : Zvalid k z) :
    asInt (run k) ≤ z ∧ (R k:ℤ) ≤ ZA z 0 1 := by
  have h := signed_nonnegative z hz.1 (fun v hv => (hz.2.1 v hv).ge)
    (by rw [hz.2.2.1]; omega) hz.2.2.2
  let u : ℤ × ℤ → ℕ := fun v => (z v).toNat
  have e : asInt u = z := funext (fun v => Int.toNat_of_nonneg (h v))
  have b : Table k u := by
    refine ⟨?_,?_,?_⟩
    · intro x; simp [u,hz.2.1 (x,0) le_rfl]
    · dsimp [u]; rw [hz.2.2.1]; omega
    · intro x y hy he
      have hh := hz.2.2.2 x y hy he
      rw [← e,cast_A] at hh
      exact_mod_cast (show (A u x y:ℤ) ≤ (u (x,y):ℤ) from hh)
  rw [← e,cast_A]
  refine ⟨fun v => ?_,by exact_mod_cast (least b).2⟩
  unfold asInt
  exact Int.ofNat_le.mpr ((least b).1 v)

lemma run_small (k : ℕ) : small (asInt (run k)) := by
  let n := stopTime (T k)
  refine ⟨(range n).image (fun i => (st i).pos), ?_⟩
  intro v hv
  change ((row n v : ℕ):ℤ) ≠ 0 at hv
  have d : dep n v ≠ 0 := by
    intro e
    simp [row,e] at hv
  unfold dep at d
  rw [Nat.count_eq_card_filter_range] at d
  obtain ⟨i,h⟩ := card_pos.mp (Nat.pos_of_ne_zero d)
  exact mem_image.mpr ⟨i, (mem_filter.mp h).1, (mem_filter.mp h).2⟩

theorem run_valid (k : ℕ) : Zvalid k (asInt (run k)) := by
  refine ⟨run_small k,?_,?_,?_⟩
  · intro v hv; simp [asInt,run,row,show ¬ 1 ≤ v.2 by omega]
  · unfold asInt
    exact_mod_cast (realized k).1.2.1
  · intro x y hy hne
    rw [cast_A]
    unfold asInt
    exact_mod_cast (realized k).1.2.2 x y hy hne

end RotorCycles
end

noncomputable section
namespace RotorCycles
open Finset

def pos (a b : ℤ) := max (a-b) 0
def edge (z w : ZTable) (d : ℤ) (v : ℤ × ℤ) :=
  pos ((z v+d)/4) ((w v+d)/4)

lemma split_sum (a : ℤ) : (a+3)/4 + (a+2)/4 + (a+1)/4 + (a+0)/4 = a := by omega

lemma pos_lo {x y : ℤ} (h : x ≤ y) (d : ℤ) :
    pos ((x+d)/4) ((y+d)/4) = 0 := max_eq_right (by omega)

lemma pos_hi {x y : ℤ} (h : y ≤ x) (d : ℤ) :
    pos ((x+d)/4) ((y+d)/4) = (x+d)/4 - (y+d)/4 := max_eq_left (by omega)

lemma edge_total (z w : ZTable) (v : ℤ × ℤ) :
    edge z w 3 v + edge z w 2 v + edge z w 1 v + edge z w 0 v = pos (z v) (w v) := by
  unfold edge
  rcases le_total (z v) (w v) with h|h
  · simp only [pos_lo h]
    unfold pos
    omega
  · simp only [pos_hi h]
    rw [pos,max_eq_left (sub_nonneg.mpr h)]
    linear_combination split_sum (z v) - split_sum (w v)

lemma pos_add (a b c d : ℤ) : pos (a+b) (c+d) ≤ pos a c + pos b d := by
  unfold pos
  omega

lemma translated_le (z w : ZTable) (S : Finset (ℤ × ℤ))
    (hs : ∀ v, z v ≠ w v → v ∈ S) (d : ℤ) (e : ℤ × ℤ) :
    (∑ v ∈ S, edge z w d (v+e)) ≤ ∑ v ∈ S, edge z w d v := by
  let f := edge z w d
  let Y := S.image (fun v => v+e)
  have inj : Set.InjOn (fun v => v+e) (S: Set (ℤ × ℤ)) :=
    fun _ _ _ _ h => add_right_cancel h
  have inc : ∑ v ∈ Y, f v ≤ ∑ v ∈ S ∪ Y, f v :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => le_max_right _ _)
  have eq : ∑ v ∈ S, f v = ∑ v ∈ S ∪ Y, f v := by
    apply sum_subset subset_union_left
    intro v _ hv
    have h : z v = w v := by by_contra h; exact hv (hs v h)
    simp [f,edge,h,pos]
  rw [← eq] at inc
  unfold Y at inc
  rw [sum_image inj] at inc
  exact inc

lemma cut_sum (z w : ZTable) (S : Finset (ℤ × ℤ))
    (hs : ∀ v, z v ≠ w v → v ∈ S) :
    (∑ v ∈ S, pos (ZA z v.1 v.2) (ZA w v.1 v.2)) ≤ ∑ v ∈ S, pos (z v) (w v) := by
  calc
    _ ≤ ∑ v ∈ S, (edge z w 3 (v+(0,1)) + edge z w 2 (v+(-1,0)) +
          edge z w 1 (v+(0,-1)) + edge z w 0 (v+(1,0))) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ _
      simp only [ZA, edge, Prod.mk_add_mk,add_zero,
        show x + -1 = x-1 by omega,show y + -1 = y-1 by omega]
      apply (pos_add _ _ _ _).trans
      apply add_le_add _ le_rfl
      apply (pos_add _ _ _ _).trans
      exact add_le_add (pos_add _ _ _ _) le_rfl
    _ ≤ ∑ v ∈ S, (edge z w 3 v + edge z w 2 v + edge z w 1 v + edge z w 0 v) := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (translated_le z w S hs _ _)
        (translated_le z w S hs _ _)) (translated_le z w S hs _ _)) (translated_le z w S hs _ _)
    _ = _ := by simp only [edge_total]

/-- On the punctured half-plane compare any two compact signed tables by a cut.
The comparison assumption is needed only where the first table is larger. -/
theorem cut {z w : ZTable} (hz : small z) (hw : small w)
    (base : ∀ v, v.2 ≤ 0 → z v ≤ w v) (source : z (0,1) ≤ w (0,1))
    (h : ∀ v, 1 ≤ v.2 → v ≠ (0,1) → w v < z v →
        z v - w v ≤ ZA z v.1 v.2 - ZA w v.1 v.2) :
    ZA z 0 1 ≤ ZA w 0 1 := by
  obtain ⟨S,hS⟩ := hz
  obtain ⟨Y,hY⟩ := hw
  let D := insert ((0,1):ℤ × ℤ) (S ∪ Y)
  have hd (v : ℤ × ℤ) (e : z v ≠ w v) : v ∈ D := by
    apply mem_insert_of_mem
    by_cases hc : z v = 0
    · exact mem_union.mpr (.inr (hY v (by omega)))
    · exact mem_union.mpr (.inl (hS v hc))
  by_contra! bad
  apply (cut_sum z w D hd).not_gt
  apply sum_lt_sum
  · intro v _
    unfold pos
    apply max_le
    · by_cases g : w v < z v
      · have p : 1 ≤ v.2 := by
          by_contra! e
          exact g.not_ge (base v (by omega))
        have q : v ≠ (0,1) := by intro a; rw [a] at g; exact g.not_ge source
        exact (h v p q g).trans (le_max_left _ _)
      · exact le_trans (by omega : z v - w v ≤ 0) (le_max_right _ _)
    · exact le_max_right _ _
  · refine ⟨(0,1),mem_insert_self _ _,?_⟩
    change pos (z (0,1)) (w (0,1)) < pos (ZA z 0 1) (ZA w 0 1)
    unfold pos
    omega

end RotorCycles
end




noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer RotorStacks Finset

def injection (n : ℕ) (x y : ℤ) : ℤ :=
  if (x,y) = (0,1) then n else 0

def Balanced (n : ℕ) (z : ZTable) : Prop :=
  small z ∧ (∀ v, v.2 ≤ 0 → z v = 0) ∧
    ∀ x y : ℤ, 1 ≤ y → z (x,y) = injection n x y + ZA z x y

def realTable (n : ℕ) := asInt (row (stopTime n))

lemma actual (n : ℕ) : Balanced n (realTable n) := by
  refine ⟨?_,?_,?_⟩
  · let t := stopTime n
    refine ⟨(range t).image (fun i => (st i).pos), ?_⟩
    intro v hv
    change ((row t v : ℕ):ℤ) ≠ 0 at hv
    have d : dep t v ≠ 0 := by intro e; simp [row,e] at hv
    unfold dep at d
    rw [Nat.count_eq_card_filter_range] at d
    obtain ⟨i,h⟩ := card_pos.mp (Nat.pos_of_ne_zero d)
    exact mem_image.mpr ⟨i, (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  · intro v hv; simp [realTable,asInt,row,show ¬ 1 ≤ v.2 by omega]
  · intro x y hy
    rw [realTable,cast_A,A_row _ _ _ hy,asInt,row,if_pos hy,injection]
    have h := congrArg (fun m : ℕ => (m:ℤ)) (completed n x y hy)
    push_cast at h
    simpa only [odometer,eq_comm] using h

/-- The contraction used for the source applies at every absorbing vertex. -/
lemma boundary_le {n : ℕ} {z w : ZTable} (hz : Balanced n z) (hw : Balanced n w)
    (m : ℤ) : ZA z m 0 ≤ ZA w m 0 := by
  obtain ⟨S,hS⟩ := hz.1
  obtain ⟨Y,hY⟩ := hw.1
  let D := insert ((m,0):ℤ × ℤ) (S ∪ Y)
  have hd (v : ℤ × ℤ) (e : z v ≠ w v) : v ∈ D := by
    apply mem_insert_of_mem
    by_cases hc : z v = 0
    · exact mem_union.mpr (.inr (hY v (by omega)))
    · exact mem_union.mpr (.inl (hS v hc))
  by_contra! bad
  apply (cut_sum z w D hd).not_gt
  apply sum_lt_sum
  · rintro ⟨x,y⟩ _
    by_cases p : 1 ≤ y
    · rw [hz.2.2 x y p,hw.2.2 x y p]
      simp [pos]
    · rw [hz.2.1 _ (show y ≤ 0 by omega),hw.2.1 _ (show y ≤ 0 by omega)]
      simp [pos]
  · refine ⟨(m,0),mem_insert_self _ _,?_⟩
    change pos (z (m,0)) (w (m,0)) < pos (ZA z m 0) (ZA w m 0)
    rw [hz.2.1 _ le_rfl,hw.2.1 _ le_rfl]
    unfold pos
    omega

lemma floor_ZA {z : ZTable} (h : ∀ v, v.2 ≤ 0 → z v=0) (m : ℤ) :
    ZA z m 0 = (z (m,1)+3)/4 := by
  simp [ZA,h (m-1,0) le_rfl,h (m+1,0) le_rfl,h (m,-1) (show (-1:ℤ) ≤ 0 by decide)]

theorem boundary_count {n : ℕ} {z : ZTable} (hz : Balanced n z) (m : ℤ) :
    (z (m,1)+3)/4 = (c n m:ℤ) := by
  have g := le_antisymm (boundary_le hz (actual n) m) (boundary_le (actual n) hz m)
  rw [floor_ZA hz.2.1,floor_ZA (actual n).2.1] at g
  rw [g,count_eq n m]
  simp [realTable,asInt,row,bottomDepartures,Int.natCast_ediv]

end RotorCycles
end


noncomputable section
namespace RotorCycles
open Finset OMA.S_oeis_a402155

/-- The radius H is a bound on a finite digit array, not an absorbing boundary. -/
def Digits (H : ℕ) (d : ZTable) : Prop :=
  (∀ v, 0 ≤ d v ∧ d v < 4) ∧
  ∀ v, d v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H

def down (d b : ZTable) (x y : ℤ) : ℤ :=
  4*b (x,y) - b (x,y+1) - b (x-1,y) - b (x+1,y) + d (x,y) - ZA d x y

def sweep (d : ZTable) : ℕ → ZTable
  | 0 => fun _ => 0
  | t+1 => fun v => down d (sweep d t) v.1 (v.2+1)

def book (H : ℕ) (d : ZTable) : ZTable := sweep d (H+1)

/-- One complete turn contributes one unit in every direction. -/
lemma split_ZA (d b : ZTable) (x y : ℤ) :
    ZA (fun v => 4*b v + d v) x y =
    b (x,y+1)+b (x-1,y)+b (x,y-1)+b (x+1,y)+ZA d x y := by
  have f (i j k : ℤ) : (4*i+j+k)/4 = i + (j+k)/4 := by omega
  unfold ZA
  simp only [f]
  have g (i j : ℤ) : (4*i+j)/4 = i+j/4 := by omega
  rw [g]
  ring

lemma zero_down (d b : ZTable) (x y : ℤ)
    (hb : ∀ v, x-1 ≤ v.1 → v.1 ≤ x+1 → y ≤ v.2 → b v = 0)
    (hd : ∀ v, x-1 ≤ v.1 → v.1 ≤ x+1 → y-1 ≤ v.2 → d v = 0) :
    down d b x y = 0 := by
  have h0 := hb (x,y) (by simp) (by simp) le_rfl
  have h1 := hb (x,y+1) (by simp) (by simp) (by simp)
  have h2 := hb (x-1,y) le_rfl (by simp;omega) le_rfl
  have h3 := hb (x+1,y) (by simp;omega) le_rfl le_rfl
  have a0 := hd (x,y) (by simp) (by simp) (by simp)
  have a1 := hd (x,y+1) (by simp) (by simp) (by simp;omega)
  have a2 := hd (x-1,y) le_rfl (by simp;omega) (by simp)
  have a3 := hd (x+1,y) (by simp;omega) le_rfl (by simp)
  have a4 := hd (x,y-1) (by simp) (by simp) le_rfl
  norm_num [down,ZA,h0,h1,h2,h3,a0,a1,a2,a3,a4]

lemma support_sweep {H : ℕ} {d : ZTable} (hd : Digits H d) (t : ℕ) (v : ℤ × ℤ)
    (e : sweep d t v ≠ 0) :
    -(H:ℤ)-t ≤ v.1 ∧ v.1 ≤ H+(t:ℤ) ∧ v.2 ≤ H := by
  induction t generalizing v with
  | zero => exact (e rfl).elim
  | succ t ih =>
    by_contra bad
    apply e
    rw [sweep]
    apply zero_down
    · intro w l r y
      by_contra ne
      have := ih w ne
      omega
    · intro w l r y
      by_contra ne
      have := hd.2 w ne
      omega

lemma stable_sweep {H : ℕ} {d : ZTable} (hd : Digits H d) (t : ℕ)
    (v : ℤ × ℤ) (high : (H:ℤ) < v.2 + t) :
    sweep d (t+1) v = sweep d t v := by
  induction t generalizing v with
  | zero =>
    by_contra h
    have b := support_sweep hd 1 v (by simpa only [sweep] using h)
    omega
  | succ t ih =>
    change down d (sweep d (t+1)) v.1 (v.2+1) = down d (sweep d t) v.1 (v.2+1)
    unfold down
    rw [ih _ (by simp only;omega), ih _ (by simp only;omega),
        ih _ (by simp only;omega), ih _ (by simp only;omega)]

theorem recurrence {H : ℕ} {d : ZTable} (hd : Digits H d) (x y : ℤ) (hy : 1 ≤ y) :
    book H d (x,y-1) = down d (book H d) x y := by
  unfold book
  rw [← stable_sweep hd (H+1) (x,y-1) (by simp only;omega)]
  change down d (sweep d (H+1)) x (y-1+1) = _
  rw [sub_add_cancel]

def Decode (n H : ℕ) (d : ZTable) : Prop :=
  Digits H d ∧ ∀ x : ℤ, book H d (x,0) = if x=0 then (n:ℤ) else 0

def above (b : ZTable) : ZTable := fun v => if 1 ≤ v.2 then b v else 0
def guess (H : ℕ) (d : ZTable) : ZTable := fun v => 4*above (book H d) v + d v

lemma decode_balanced {n H : ℕ} {d : ZTable} (h : Decode n H d) :
    Balanced n (guess H d) := by
  have limit (v : ℤ × ℤ) (hv : v.2 ≤ 0) : guess H d v = 0 := by
    have z : d v=0 := by by_contra ne; have := h.1.2 _ ne;omega
    simp [guess,above,z,show ¬ 1 ≤ v.2 by omega]
  refine ⟨?_,limit,?_⟩
  · let X := (2:ℤ)*H+1
    refine ⟨Icc (-X) X ×ˢ Icc 1 (H:ℤ),?_⟩
    intro v hv
    have hy : 1 ≤ v.2 := by by_contra! e;exact hv (limit _ (by omega))
    simp only [mem_product,mem_Icc,X]
    by_cases a : d v=0
    · have b : sweep d (H+1) v ≠ 0 := by
        intro b
        simp [guess,above,hy,book,a,b] at hv
      have := support_sweep h.1 _ _ b
      omega
    · have := h.1.2 _ a
      omega
  · intro x y hy
    let b := book H d
    have low : above b (x,y-1) + injection n x y = b (x,y-1) := by
      rcases hy.eq_or_lt with e|e
      · subst y
        simp [above,injection,b,h.2]
      · simp [above,injection,show 1 ≤ y-1 by omega,show y ≠ 1 by omega]
    have step := recurrence h.1 x y hy
    change 4*above b (x,y) + d (x,y) =
      injection n x y + ZA (fun v => 4*above b v + d v) x y
    rw [split_ZA]
    have cut (i j : ℤ) (p : 1 ≤ j) : above b (i,j)=b (i,j) := if_pos p
    rw [cut _ _ hy,cut x (y+1) (by omega),cut (x-1) _ hy,cut (x+1) _ hy]
    change b (x,y-1) = down d b x y at step
    unfold down at step
    linarith only [low,step]

def exitValue (H : ℕ) (d : ZTable) (m : ℤ) :=
  book H d (m,1) + (d (m,1)+3)/4

theorem readout {n H : ℕ} {d : ZTable} (h : Decode n H d) (m : ℤ) :
    exitValue H d m = (c n m:ℤ) := by
  rw [← boundary_count (decode_balanced h)]
  simp only [guess,above,le_refl,if_true,exitValue]
  omega

end RotorCycles
end

/-!
Acyclicity at the actual stopping times, including the unvisited sites.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
The stopping times, stack formulas and return proof in Readout.lean use
@kamn's PR 188176. See that file for the original credits.
-/
noncomputable section
namespace RotorDual
open Finset Compass RotorDepartures RotorOdometer RotorReturns RotorCycles
open OMA.S_oeis_a402155

def U (n : ℕ) := row (stopTime n)
def flow (n : ℕ) := J (U n)

def stamp (R : ℤ) (v : Pt) : ℕ → ℤ
  | 0 => -R-v.1
  | t+1 => if (st t).pos = v then (t:ℤ)+1 else stamp R v t

theorem last_spec (R : ℤ) (v : Pt) (T : ℕ) :
    (dep T v = 0 ∧ stamp R v T = -R-v.1) ∨
    ∃ t < T, (st t).pos = v ∧ dep T v = dep t v + 1 ∧ stamp R v T = (t:ℤ)+1 := by
  induction T with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ T ih =>
    by_cases h : (st T).pos = v
    · exact Or.inr ⟨T,by omega,h,by simp [dep,Nat.count_succ,h],by simp [stamp,h]⟩
    · rw [show dep (T+1) v = dep T v by simp [dep,Nat.count_succ,h],stamp,if_neg h]
      rcases ih with a|⟨t,ht,x,y,z⟩
      · exact Or.inl a
      · exact Or.inr ⟨t,by omega,x,y,z⟩

theorem stamp_ge (R : ℤ) {v : Pt} {t T : ℕ} (ht : t < T) (h : (st t).pos = v) :
    (t:ℤ)+1 ≤ stamp R v T := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [stamp]
    split
    · omega
    · rename_i ne
      have neq : t ≠ T := fun eq => ne (eq ▸ h)
      exact ih (by omega)

lemma step_last (t : ℕ) {v : Pt} (hv : 1 ≤ v.2) (h : (st t).pos = v) :
    (st (t+1)).pos = neighbor v (lastDir true (dep t v+1)) := by
  have hz : v.2 ≠ 0 := by omega
  rw [next_eq,step,if_neg (by rw [h]; exact hz)]
  simp only [h,phase_eq t v hz]
  rcases v with ⟨x,y⟩
  have hn := Nat.mod_lt (dep t (x,y)) (by decide : 0 < 4)
  interval_cases e : dep t (x,y)%4 <;>
    simp [dir,lastDir,Nat.add_mod,neighbor,e,Prod.mk_add_mk,sub_eq_add_neg]

theorem ordered (n : ℕ) (R : ℤ) :
    Ranked R (fun v => lastDir true (U n v)) (fun v => stamp R v (stopTime n)) := by
  intro v hv hw
  dsimp only at hw ⊢
  have hy : 1 ≤ v.2 := (mem_Icc.mp (mem_product.mp hv).2).1
  have eu : U n v = dep (stopTime n) v := if_pos hy
  rcases last_spec R v (stopTime n) with ⟨hd,hs⟩|⟨t,ht,h,hd,hs⟩
  · have w : neighbor v (lastDir true (U n v)) = (v.1-1,v.2) := by
      rw [eu,hd]; rfl
    rw [w,hs]
    have hx : 1-R ≤ v.1 := (mem_Icc.mp (mem_product.mp hv).1).1
    rcases last_spec R (v.1-1,v.2) (stopTime n) with ⟨_,e⟩|⟨j,_,_,_,e⟩
    · rw [e]; dsimp; omega
    · rw [e]; omega
  · have next : (st (t+1)).pos = neighbor v (lastDir true (U n v)) := by
      rw [eu,hd,step_last t hy h]
    have lt : t+1 < stopTime n := by
      by_contra! bad
      have eq : t+1 = stopTime n := by omega
      have hp : 1 ≤ (st (stopTime n)).pos.2 := by
        rw [← eq,next]; exact (mem_Icc.mp (mem_product.mp hw).2).1
      have hn : n ≠ 0 := by intro hn; simp [hn,stopTime] at ht
      have floor : (st (stopTime n)).pos.2 = 0 := by
        rw [stopTime,if_neg hn]
        exact Nat.nth_mem_of_infinite infinitely_many_landings _
      omega
    rw [hs]
    exact lt_of_lt_of_le (by omega) (stamp_ge R lt next)

/-- Strict gain for the actual current, without an assumed forest. -/
theorem actual_gain {n : ℕ} {R : ℤ} (hR : 1 ≤ R) (hu : Supported R (U n))
    {ψ : Pt → ℤ} (h : Vanish R ψ) {r : Pt} (hr : r ∈ faces R) :
    2 * ψ r + excess R ψ ≤ gain R (flow n) ψ :=
  strict_gain hR hu (ordered n R) h hr

theorem floor_flow (n : ℕ) (x : ℤ) :
    flow n (true,x-1,0) = (c n x : ℤ) := by
  rw [flow,southJ,sub_add_cancel]
  have h := boundary_count (actual n) x
  change ((U n (x,1):ℤ)+3)/4 = _ at h
  have a : U n (x,0) = 0 := by simp [U,row]
  norm_num [h,a]

theorem divergence (n : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    flow n (false,x,y-1) - flow n (false,x-1,y-1)
    + flow n (true,x-1,y-1) - flow n (true,x-1,y) = injection n x y := by
  let z := realTable n
  have eq := (actual n).2.2 x y hy
  have self := split_sum (z (x,y))
  simp only [flow,eastJ,southJ,sub_add_cancel]
  unfold ZA at eq
  change (z (x,y)+2)/4 - z (x+1,y)/4 - ((z (x-1,y)+2)/4 - z (x,y)/4)
      + ((z (x,y)+3)/4 - (z (x,y-1)+1)/4) -
        ((z (x,y+1)+3)/4 - (z (x,y)+1)/4) = _
  rw [add_zero] at self
  change z (x,y) = injection n x y + ((z (x,y+1)+3)/4 + (z (x-1,y)+2)/4 +
    (z (x,y-1)+1)/4 + z (x+1,y)/4) at eq
  linarith only [eq,self]

/-- Empty collar. The integer radius is a book-keeping device, never an
absorbing side condition on the walk. -/
def Fits (R : ℤ) (n : ℕ) : Prop :=
  2 ≤ R ∧ ∀ p, U n p ≠ 0 → 1-R < p.1 ∧ p.1 < R ∧ 1 ≤ p.2 ∧ p.2 < R

lemma fits_support {R : ℤ} {n : ℕ} (b : Fits R n) : Supported R (U n) := by
  intro v h
  by_contra ne
  have g := b.2 _ ne
  exact h (by simp only [verts,mem_product,mem_Icc]; omega)

theorem large (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, Fits R n := by
  obtain ⟨S,hS⟩ := (actual n).1
  let size (p : Pt) := |p.1| + |p.2| + 2
  obtain ⟨q,_,maximal⟩ := exists_max_image (insert ((0,0):Pt) S) size
    ⟨(0,0),mem_insert_self _ _⟩
  refine ⟨size q,fun R hR => ⟨?_,?_⟩⟩
  · have := maximal _ (mem_insert_self _ _)
    norm_num [size] at this hR
    omega
  · intro p hp
    have he : realTable n p ≠ 0 := by
      change (U n p:ℤ) ≠ 0
      exact_mod_cast hp
    have hy : 1 ≤ p.2 := by by_contra hn; simp [U,row,hn] at hp
    have le := (maximal p (mem_insert_of_mem (hS p he))).trans hR
    unfold size at le
    have a := le_abs_self p.1
    have b := neg_le_abs p.1
    have c := le_abs_self p.2
    omega

end RotorDual
end

/-!
A two-time estimate for the full south-first trajectory.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset RotorCycles OMA.S_oeis_a402155

variable {R : ℤ} {i j : ℕ}

def correction (i j : ℕ) (e : Edge) :=
  flow j e - flow i e - baseCurrent ((j:ℤ)-i) e

def stream (R : ℤ) (i j : ℕ) := sheet R (correction i j)

theorem divergence_shift (n : ℕ) (x y : ℤ) (hy : 0 ≤ y) :
    flow n (false,x+1,y) - flow n (false,x,y)
      + flow n (true,x,y) - flow n (true,x,y+1) = baseCurrent n (true,x,y) := by
  have eq := divergence n (x+1) (y+1) (by omega)
  simp only [add_sub_cancel_right] at eq
  rw [eq]
  unfold injection baseCurrent direct
  simp [show x+1=0 ↔ x = -1 by omega]

lemma top_flow (b : Fits R i) (x : ℤ) : flow i (true,x,R) = 0 := by
  have z (v : Pt) (h : R ≤ v.2) : U i v = 0 := by
    by_contra ne
    exact (b.2 v ne).2.2.2.not_ge h
  rw [flow,southJ,z _ (by simp),z _ le_rfl]
  decide

lemma side_flow (b : Fits R i) (x y : ℤ) (h : x = -R ∨ x = R) :
    flow i (false,x,y) = 0 := by
  have z (v : Pt) (a : v.1 ≤ 1-R ∨ R ≤ v.1) : U i v = 0 := by
    by_contra ne
    have := b.2 v ne
    omega
  rw [flow,eastJ,z _ (by simp only; omega),z _ (by simp only; omega)]
  decide

lemma close (bi : Fits R i) (bj : Fits R j) : Closed R (correction i j) := by
  have hR := bi.1
  constructor
  · intro x y hy
    have z (k x : ℤ) : baseCurrent k (false,x,y) = 0 := rfl
    have z' (k : ℤ) : baseCurrent k (true,x,y+1) = 0 := by
      simp [baseCurrent,direct,show y+1 ≠ 0 by omega]
    have linear : baseCurrent ((j:ℤ)-i) (true,x,y) =
        baseCurrent j (true,x,y) - baseCurrent i (true,x,y) := by
      unfold baseCurrent; split <;> ring
    simp only [correction,z,z',linear]
    linarith only [divergence_shift j x y hy,divergence_shift i x y hy]
  · constructor
    · intro x
      simp [correction,top_flow bi,top_flow bj,baseCurrent,direct,show R ≠ 0 by omega]
    · intro x y h
      simp [correction,side_flow bi _ _ h,side_flow bj _ _ h,baseCurrent,direct]

theorem connect (bi : Fits R i) (bj : Fits R j) :
    Connects R (flow i) (flow j) ((j:ℤ)-i) (stream R i j) :=
  ⟨vanish_sheet (close bi bj),integrating (close bi bj)⟩

theorem direct_flow (i : ℕ) : flow i direct = (c i 0:ℤ) := by
  simpa [direct] using floor_flow i 0

theorem two_time (bi : Fits R i) (bj : Fits R j) {r s : Pt}
    (hr : r ∈ faces R) (hs : s ∈ faces R) :
    2*((j:ℤ)-i)*c j 0 - ((j:ℤ)-i)^2 + 2*stream R i j r + excess R (stream R i j)
      ≤ energy R (flow j) - energy R (flow i) ∧
    energy R (flow j) - energy R (flow i)
      ≤ 2*((j:ℤ)-i)*c i 0 + ((j:ℤ)-i)^2 + 2*stream R i j s - excess R (stream R i j) := by
  have v := variation (show 1 ≤ R from le_trans (by decide) bi.1)
    (fits_support bi) (fits_support bj) (ordered i R) (ordered j R) (connect bi bj) hr hs
  rw [← direct_flow,← direct_flow]
  exact v

theorem oscillation (bi : Fits R i) (bj : Fits R j) {r s : Pt}
    (hr : r ∈ faces R) (hs : s ∈ faces R) :
    stream R i j r - stream R i j s + excess R (stream R i j) ≤
      ((j:ℤ)-i) * ((j:ℤ)-i-((c j 0:ℤ)-c i 0)) := by
  obtain ⟨u,v⟩ := two_time bi bj hr hs
  linarith only [u,v]

theorem landing_step (n : ℕ) (x : ℤ) :
    (c (n+1) x:ℤ) - c n x = if a (n+1)=x then 1 else 0 := by
  have u : c (n+1) x = c n x + if a (n+1)=x then 1 else 0 := by
    simp only [c,card_filter]
    rw [sum_Icc_succ_top (by omega)]
  rw [u]
  split <;> simp

theorem floor_change (bi : Fits R i) (bj : Fits R (i+1)) (x : ℤ)
    (hl : -R ≤ x) (hr : x < R) :
    stream R i (i+1) (x+1,0) - stream R i (i+1) (x,0) =
      (if a (i+1)=x+1 then (1:ℤ) else 0) - if x+1=0 then 1 else 0 := by
  have m : (true,x,(0:ℤ)) ∈ edges R := by
    have := bi.1
    simp [edges,hedges,vedges]
    omega
  have z (n : ℕ) : flow n (true,x,0) = (c n (x+1):ℤ) := by
    simpa using floor_flow n (x+1)
  have eq := (connect bi bj).2 _ m
  rw [z,z,landing_step] at eq
  change stream R i (i+1) (x+1,0) - stream R i (i+1) (x,0) = _ at eq
  rw [eq]
  simp [baseCurrent,direct,show x+1=0 ↔ x=-1 by omega]

end RotorDual
end

/-!
Exact one-walker current and energy increments for A402155.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset Compass OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ}

def posMark (m : ℤ) : ℤ := if 0 < m then 1 else 0
def negMark (m : ℤ) : ℤ := if m < 0 then 1 else 0

theorem centers (bi : Fits R n) (bj : Fits R (n+1)) :
    stream R n (n+1) (-1,0) = negMark (a (n+1)) ∧
    stream R n (n+1) (0,0) = -posMark (a (n+1)) := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  have eq := floor_change bi bj (-1) (by omega) (by omega)
  norm_num at eq
  have b := floor_change bi bj
  have hv := (connect bi bj).1
  unfold negMark posMark
  rcases le_total (a (n+1)) 0 with a|a
  · have t := rightGround hR hv b a
    split_ifs <;> omega
  · have t := leftGround hR hv b a
    split_ifs <;> omega

lemma left_face (hR : 1 ≤ R) : ((-1,0):Pt) ∈ faces R := by simp [faces]; omega
lemma right_face (hR : 1 ≤ R) : ((0,0):Pt) ∈ faces R := by simp [faces]; omega

theorem exact_step (bi : Fits R n) (bj : Fits R (n+1)) :
    energy R (flow (n+1)) - energy R (flow n) =
      2*(c n 0:ℤ) + 1 - 2*posMark (a (n+1)) ∧
    excess R (stream R n (n+1)) = 0 := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  obtain ⟨u,v⟩ := two_time bi bj (left_face hR) (right_face hR)
  obtain ⟨l,r⟩ := centers bi bj
  have d := landing_step n 0
  have z := excess_nonneg R (stream R n (n+1))
  have p : ((↑(n+1):ℤ)-n) = 1 := by omega
  rw [p,l] at u
  rw [p,r] at v
  unfold posMark negMark at *
  split_ifs at * <;> omega

/-- The two central faces give both extrema of the one-walker stream. -/
theorem step_range (bi : Fits R n) (bj : Fits R (n+1)) (p : Pt) (hp : p ∈ faces R) :
    -posMark (a (n+1)) ≤ stream R n (n+1) p ∧
    stream R n (n+1) p ≤ negMark (a (n+1)) := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  have u := oscillation bi bj (left_face hR) hp
  have v := oscillation bi bj hp (right_face hR)
  obtain ⟨l,r⟩ := centers bi bj
  have d := landing_step n 0
  have z := excess_nonneg R (stream R n (n+1))
  have q : ((↑(n+1):ℤ)-n) = 1 := by omega
  rw [q,l] at u
  rw [q,r] at v
  unfold posMark negMark at *
  split_ifs at * <;> omega

lemma ends {e : Edge} (he : e ∈ edges R) : e.2 ∈ faces R ∧ edgeTip e ∈ faces R := by
  rcases e with ⟨d,x,y⟩
  cases d <;> simp [edges,hedges,vedges,faces,edgeTip] at he ⊢ <;> omega

lemma outside {u : Pt → ℕ} (hu : Supported R u) {e : Edge} (he : e ∉ edges R) :
    J u e = 0 := by
  have nil (d : Compass) : stake u d e = 0 := by
    rw [stake]
    split
    · rename_i ht
      have a : org e d ∉ verts R := by
        intro h
        have id : incident (org e d) d = e := by
          rcases e with ⟨b,x,y⟩
          cases d <;> simp [along,incident,org,sw,se,nw] at ht ⊢ <;> simp [ht]
        exact he (id ▸ incident_mem h d)
      rw [hu _ a]
      cases d <;> decide
    · rfl
  simp [J,nil]

theorem one_edge (n : ℕ) (e : Edge) :
    |flow (n+1) e - flow n e| ≤ 1 ∧
    (a (n+1) = 0 → flow (n+1) e - flow n e = baseCurrent 1 e) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := large (n+1)
  let R := max b d
  have bi := hb R (le_max_left _ _)
  have bj := hd R (le_max_right _ _)
  by_cases hm : e = direct
  · subst e
    rw [direct_flow,direct_flow,landing_step]
    simp only [baseCurrent,if_true]
    split <;> simp_all
  have em : baseCurrent 1 e = 0 := if_neg hm
  rw [em]
  by_cases h : e ∈ edges R
  · have z := (connect bi bj).2 e h
    rw [baseCurrent,if_neg hm,sub_zero,diff] at z
    obtain ⟨u,v⟩ := ends h
    have l := step_range bi bj _ u
    have r := step_range bi bj _ v
    rw [← z,abs_le]
    unfold posMark negMark at l r
    split_ifs at * <;> omega
  · rw [flow,flow,outside (fits_support bi) h,outside (fits_support bj) h]
    simp

/-- Total energy on the infinite half-plane, defined without choosing a box. -/
def E (n : ℕ) : ℤ := ∑ᶠ e : Edge, (flow n e ^ 2 - bias e * flow n e)

theorem total (b : Fits R n) : E n = energy R (flow n) := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_contra h
  have z : flow n e = 0 := outside (fits_support b) h
  exact he (by simp [z])

theorem increment (n : ℕ) :
    E (n+1) - E n = 2*(c n 0:ℤ) + 1 - 2*posMark (a (n+1)) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := large (n+1)
  have bi := hb (max b d) (le_max_left _ _)
  have bj := hd (max b d) (le_max_right _ _)
  rw [total bi,total bj]
  exact (exact_step bi bj).1

theorem integral (N : ℕ) : E N =
    2*(∑ n ∈ range N, (c n 0:ℤ)) + N - 2*(∑ n ∈ range N, posMark (a (n+1))) := by
  induction N with
  | zero =>
    have z : ∀ v, U 0 v = 0 := by intro v; simp [U,RotorCycles.row,RotorOdometer.stopTime,RotorDepartures.dep]
    have empty (e : Edge) : flow 0 e = 0 := by
      simp [flow,J,stake,z,paid]
    simp [E,empty]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    have := increment n
    omega

end RotorDual
end

/-!
The actual extremal stream and a simultaneous integer response estimate.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
This extends the free-sink variational principle of Ho2ru (Left to Solve
note 2743439) with a canonical choice and a response to arbitrary edge data.
-/
noncomputable section
namespace RotorDual
open Finset Compass OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ} {z : Pt → ℤ} {w : Edge → ℤ}

def candidate (n : ℕ) (w : Edge → ℤ) (z : Pt → ℤ) (e : Edge) :=
  baseCurrent n e + w e + diff z e

def values (R : ℤ) (n : ℕ) (w : Edge → ℤ) : Set ℤ :=
  {p | ∃ z : Pt → ℤ, Vanish R z ∧ energy R (candidate n w z) = p}

def price (R : ℤ) (n : ℕ) (w : Edge → ℤ) := sInf (values R n w)
def linearCost (R : ℤ) (n : ℕ) (w : Edge → ℤ) :=
  ∑ e ∈ edges R, (2 * flow n e - bias e) * w e
def quad (R : ℤ) (w : Edge → ℤ) := ∑ e ∈ edges R, w e ^ 2

lemma nonempty (R : ℤ) (n : ℕ) (w : Edge → ℤ) : (values R n w).Nonempty :=
  ⟨_,0,fun _ _ _ => rfl,rfl⟩

lemma lower_zero (R : ℤ) (n : ℕ) (w : Edge → ℤ) :
    0 ∈ lowerBounds (values R n w) := by
  rintro _ ⟨z,_,rfl⟩
  apply sum_nonneg
  intro e _
  generalize candidate n w z e = t
  unfold bias
  split
  · simpa using sq_nonneg t
  · have h := slack_nonneg t
    unfold slack at h
    linarith only [h,le_abs_self t]

lemma price_le (n : ℕ) (w : Edge → ℤ) (hz : Vanish R z) :
    price R n w ≤ energy R (candidate n w z) := by
  exact csInf_le (s := values R n w) ⟨0,lower_zero _ _ _⟩ ⟨z,hz,rfl⟩

lemma price_bound {p : ℤ}
    (h : ∀ z, Vanish R z → p ≤ energy R (candidate n w z)) : p ≤ price R n w := by
  apply le_csInf (nonempty _ _ _)
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

lemma vacant (v : Pt) : U 0 v = 0 := by
  simp [U,RotorCycles.row,RotorOdometer.stopTime,RotorDepartures.dep]

lemma vacant_flow (e : Edge) : flow 0 e = 0 := by
  simp [flow,J,stake,vacant,paid]

def canonical (R : ℤ) (n : ℕ) := stream R 0 n

lemma baseline (b : Fits R n) :
    Vanish R (canonical R n) ∧ ∀ e ∈ edges R,
      diff (canonical R n) e = flow n e - baseCurrent n e := by
  have a : Fits R 0 := ⟨b.1,by simp [vacant]⟩
  have f := connect a b
  exact ⟨f.1,fun e he => by simpa only [canonical,vacant_flow,sub_zero,Nat.cast_zero] using f.2 e he⟩

lemma canonical_energy (b : Fits R n) :
    energy R (candidate n 0 (canonical R n)) = energy R (flow n) := by
  apply sum_congr rfl
  intro e he
  have a : candidate n 0 (canonical R n) e = flow n e := by
    simp only [candidate,(baseline b).2 _ he,Pi.zero_apply]
    ring
  rw [a]

lemma diff_sub (x y : Pt → ℤ) (e : Edge) :
    diff (x-y) e = diff x e - diff y e := by
  simp only [diff,Pi.sub_apply]
  ring

theorem root_inequality (b : Fits R n) (hz : Vanish R z) {r : Pt} (hr : r ∈ faces R) :
    energy R (flow n) + 2 * (z r - canonical R n r) +
      excess R (z - canonical R n) ≤ energy R (candidate n 0 z) := by
  have v : Vanish R (z - canonical R n) := by
    intro f hf side
    simp only [Pi.sub_apply,hz _ hf side,(baseline b).1 _ hf side,sub_zero]
  have g := actual_gain (le_trans (by decide) b.1) (fits_support b) v hr
  have eq : energy R (candidate n 0 z) - energy R (flow n) =
      gain R (flow n) (z-canonical R n) := by
    unfold energy gain
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    rw [diff_sub,(baseline b).2 e he,candidate,Pi.zero_apply]
    ring
  simp only [Pi.sub_apply] at g
  linarith only [eq,g]

lemma top_face (h : 2 ≤ R) : ((0,R):Pt) ∈ faces R := by simp [faces]; omega

theorem optimal (b : Fits R n) : price R n 0 = energy R (flow n) := by
  apply le_antisymm
  · exact (price_le n 0 (baseline b).1).trans_eq (canonical_energy b)
  apply price_bound
  intro z hz
  have t := top_face b.1
  have u := root_inequality b hz t
  rw [hz _ t (Or.inr (Or.inr rfl)),(baseline b).1 _ t (Or.inr (Or.inr rfl))] at u
  have := excess_nonneg R (z - canonical R n)
  omega

/-- The source stream is pointwise greatest among the minimizing streams.
All minimizing currents differ from the true one by at most a unit per edge. -/
theorem greatest (b : Fits R n) (hz : Vanish R z)
    (he : energy R (candidate n 0 z) = price R n 0) :
    (∀ r ∈ faces R, z r ≤ canonical R n r) ∧
    (∀ e ∈ edges R, |candidate n 0 z e - flow n e| ≤ 1) := by
  rw [optimal b] at he
  have all := fun {r} (hr : r ∈ faces R) => root_inequality b hz hr
  have t := top_face b.1
  have u := all t
  rw [hz _ t (Or.inr (Or.inr rfl)),(baseline b).1 _ t (Or.inr (Or.inr rfl))] at u
  have pos := excess_nonneg R (z - canonical R n)
  constructor
  · intro r hr
    have := all hr
    omega
  · intro e hm
    have lim : slack (diff (z-canonical R n) e) ≤ excess R (z-canonical R n) :=
      single_le_sum (f := fun a => slack (diff (z-canonical R n) a))
        (fun _ _ => slack_nonneg _) hm
    have eq : diff (z-canonical R n) e = candidate n 0 z e - flow n e := by
      rw [diff_sub,(baseline b).2 _ hm,candidate,Pi.zero_apply]
      ring
    rw [eq] at lim
    have s : slack (candidate n 0 z e - flow n e) ≤ 0 := by omega
    generalize candidate n 0 z e - flow n e = k at *
    unfold slack at s
    rw [← sq_abs] at s
    nlinarith [abs_nonneg k]

/-- Integrality is needed for this scalar inequality. -/
lemma scalar (d a : ℤ) : 0 ≤ slack d + 2*d*a + 2*a^2 := by
  have x := slack_nonneg (d+a)
  have y := slack_nonneg a
  have z := abs_sub (d+a) a
  rw [add_sub_cancel_right] at z
  unfold slack at *
  linarith only [x,y,z]

theorem response (b : Fits R n) (w : Edge → ℤ) :
    |price R n w - price R n 0 - linearCost R n w| ≤ quad R w := by
  rw [optimal b,abs_le]
  constructor
  · have lower : energy R (flow n) + linearCost R n w - quad R w ≤ price R n w := by
      apply price_bound
      intro z hz
      let g := z - canonical R n
      have v : Vanish R g := by
        intro f hf side
        simp only [g,Pi.sub_apply,hz _ hf side,(baseline b).1 _ hf side,sub_zero]
      have t := top_face b.1
      have a := actual_gain (le_trans (by decide) b.1) (fits_support b) v t
      rw [v _ t (Or.inr (Or.inr rfl))] at a
      have cmp : energy R (flow n) + linearCost R n w - quad R w +
          (gain R (flow n) g - excess R g) ≤ energy R (candidate n w z) := by
        simp only [energy,linearCost,quad,gain,excess,← sum_add_distrib,← sum_sub_distrib]
        apply sum_le_sum
        intro e he
        have q : candidate n w z e = flow n e + diff g e + w e := by
          unfold g
          rw [candidate,diff_sub,(baseline b).2 _ he]
          ring
        rw [q]
        linarith only [scalar (diff g e) (w e)]
      linarith only [a,cmp]
    omega
  · have eq : energy R (candidate n w (canonical R n)) =
        energy R (flow n) + linearCost R n w + quad R w := by
      simp only [energy,linearCost,quad,← sum_add_distrib]
      apply sum_congr rfl
      intro e he
      rw [candidate,(baseline b).2 e he]
      ring
    have := price_le n w (baseline b).1
    omega

end RotorDual
end

/-!
Response at every floor edge, with one universal additive constant.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ}

def probe (m : ℤ) (e : Edge) : ℤ := if e = (true,m-1,0) then 1 else 0
def slope (R : ℤ) (n : ℕ) (m : ℤ) := price R n (probe m) - price R n 0

theorem floor_response (b : Fits R n) (m : ℤ) (lo : 1-R ≤ m) (hi : m ≤ R) :
    |slope R n m - 2 * (c n m:ℤ)| ≤ 1 := by
  have mE : (true,m-1,(0:ℤ)) ∈ edges R := by
    have := b.1
    simp [edges,hedges,vedges]
    omega
  have lin : linearCost R n (probe m) = 2 * (c n m:ℤ) := by
    simp [linearCost,probe,mul_ite,mE,floor_flow,bias]
  have q : quad R (probe m) = 1 := by
    simp [quad,probe,ite_pow,mE]
  have e := response b (probe m)
  rw [lin,q] at e
  exact e

theorem simultaneous (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, ∀ m : ℤ, 1-R ≤ m → m ≤ R →
    |slope R n m - 2 * (c n m:ℤ)| ≤ 1 := by
  obtain ⟨K,h⟩ := large n
  exact ⟨K,fun R hr => floor_response (h R hr)⟩

/-- The original target, separately for each fixed m. The minimum is
over a finite rectangle of integer arrays with three zero sides. -/
theorem response_iff (m : ℤ) :
    (∃ B : ℝ, ∀ n : ℕ, |(c n m:ℝ)-n*q m| ≤ B) ↔
    (∃ D : ℝ, ∀ n : ℕ, ∃ K : ℤ, ∀ R ≥ K, |(slope R n m:ℝ)-2*n*q m| ≤ D) := by
  have approx (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, |(slope R n m:ℝ)-2*(c n m:ℝ)| ≤ 1 := by
    obtain ⟨K,h⟩ := simultaneous n
    refine ⟨max K (|m|+1),fun R hr => ?_⟩
    obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
    have x := le_abs_self m
    have y := neg_le_abs m
    exact_mod_cast h R hr1 m (by omega) (by omega)
  constructor
  · rintro ⟨B,h⟩
    refine ⟨2*B+1,fun n => ?_⟩
    obtain ⟨K,hK⟩ := approx n
    refine ⟨K,fun R hr => ?_⟩
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h n),abs_le.mp (hK R hr)]
  · rintro ⟨D,h⟩
    refine ⟨(D+1)/2,fun n => ?_⟩
    obtain ⟨K,hK⟩ := approx n
    obtain ⟨L,hL⟩ := h n
    have a := hK (max K L) (le_max_left _ _)
    have b := hL (max K L) (le_max_right _ _)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

/-- No limits or harmonic measure enter the remaining doubled-slope test. -/
theorem doubling_iff (m : ℤ) :
    (∃ B : ℕ, ∀ n : ℕ, |(c (2*n) m:ℤ)-2*c n m| ≤ B) ↔
    (∃ D : ℕ, ∀ n : ℕ, ∃ K : ℤ, ∀ R ≥ K, |slope R (2*n) m-2*slope R n m| ≤ D) := by
  have eq (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K,
      |(slope R (2*n) m-2*slope R n m)-2*((c (2*n) m:ℤ)-2*c n m)| ≤ 3 := by
    obtain ⟨K,h⟩ := simultaneous n
    obtain ⟨L,g⟩ := simultaneous (2*n)
    refine ⟨max (max K L) (|m|+1),fun R hr => ?_⟩
    obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
    obtain ⟨hr3,hr4⟩ := max_le_iff.mp hr1
    have x := le_abs_self m
    have y := neg_le_abs m
    have a := h R hr3 m (by omega) (by omega)
    have b := g R hr4 m (by omega) (by omega)
    rw [abs_le] at a b ⊢
    omega
  constructor
  · rintro ⟨B,h⟩
    refine ⟨2*B+3,fun n => ?_⟩
    obtain ⟨K,hK⟩ := eq n
    refine ⟨K,fun R hr => ?_⟩
    have a := abs_le.mp (h n)
    have b := abs_le.mp (hK R hr)
    rw [abs_le]
    omega
  · rintro ⟨D,h⟩
    refine ⟨(D+3)/2,fun n => ?_⟩
    obtain ⟨K,hK⟩ := eq n
    obtain ⟨L,hL⟩ := h n
    have a := abs_le.mp (hK (max K L) (le_max_left _ _))
    have b := abs_le.mp (hL (max K L) (le_max_right _ _))
    rw [abs_le]
    omega

end RotorDual
end

/-!
An intrinsic static problem, with no prescribed radius. The admissible
variables are compact integer currents on the upper half-lattice.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

def SmallEdge (K : Edge → ℤ) :=
  ∃ S : Finset Edge, ∀ e, K e ≠ 0 → e ∈ S ∧ 0 ≤ e.2.2

def Feasible (n : ℕ) (K : Edge → ℤ) : Prop :=
  SmallEdge K ∧ ∀ x y : ℤ, 0 ≤ y →
    K (false,x+1,y) - K (false,x,y) + K (true,x,y) - K (true,x,y+1) =
    if x = -1 ∧ y = 0 then (n:ℤ) else 0

def totalCost (K : Edge → ℤ) : ℤ := ∑ᶠ e : Edge, (K e ^ 2 - bias e * K e)
def costs (n : ℕ) (w : Edge → ℤ) := {p : ℤ | ∃ K, Feasible n K ∧ totalCost (K+w) = p}
def minimumCost (n : ℕ) (w : Edge → ℤ) : ℤ := sInf (costs n w)

variable {n : ℕ} {R : ℤ} {K w : Edge → ℤ}

lemma feasible (n : ℕ) : Feasible n (flow n) := by
  obtain ⟨B,hB⟩ := large n
  constructor
  · refine ⟨edges B, fun e he => ?_⟩
    have a : e ∈ edges B := by
      by_contra hm
      exact he (outside (fits_support (hB B le_rfl)) hm)
    exact ⟨a,(mem_Icc.mp (mem_product.mp (ends a).1).2).1⟩
  · intro x y hy
    rw [divergence_shift _ _ _ hy]
    simp [baseCurrent,direct]

lemma box_edge (hk : SmallEdge K) : ∃ B : ℤ, ∀ R ≥ B, ∀ e, e ∉ edges R → K e = 0 := by
  obtain ⟨S,hS⟩ := hk
  let size (e : Edge) := |e.2.1| + e.2.2 + 2
  obtain ⟨f,_,maximal⟩ := exists_max_image (insert direct S) size ⟨_,mem_insert_self _ _⟩
  refine ⟨size f,fun R hR e he => ?_⟩
  by_contra h
  obtain ⟨m,ny⟩ := hS e h
  have le := (maximal e (mem_insert_of_mem m)).trans hR
  apply he
  rcases e with ⟨b,x,y⟩
  have a := le_abs_self x
  have c := neg_le_abs x
  cases b <;> simp [size,edges,hedges,vedges] at le ny ⊢ <;> omega

lemma total_cost_eq (h : ∀ e, e ∉ edges R → K e = 0) : totalCost K = energy R K := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_contra no
  exact he (by simp [h e no])

lemma closed_feasible (hk : Feasible n K) (hR : 1 ≤ R)
    (off : ∀ e, e ∉ edges (R-1) → K e = 0) :
    Closed R (fun e => K e - baseCurrent n e) := by
  constructor
  · intro x y hy
    have a := hk.2 x y hy
    simp [baseCurrent,direct,show y+1 ≠ 0 by omega] at *
    omega
  · constructor
    · intro x
      have no : (true,x,R) ∉ edges (R-1) := by simp [edges,hedges,vedges]
      simp [off _ no,baseCurrent,direct,show R ≠ 0 by omega]
    · intro x y he
      have no : (false,x,y) ∉ edges (R-1) := by simp [edges,hedges,vedges]; omega
      simp [off _ no,baseCurrent,direct]

lemma competitor (hk : Feasible n K) (hw : SmallEdge w) :
    ∃ B : ℤ, ∀ R ≥ B, price R n w ≤ totalCost (K+w) := by
  obtain ⟨A,ha⟩ := box_edge hk.1
  obtain ⟨C,hc⟩ := box_edge hw
  refine ⟨max 1 (max (A+1) C),fun R hR => ?_⟩
  obtain ⟨r,ac⟩ := max_le_iff.mp hR
  obtain ⟨a,c⟩ := max_le_iff.mp ac
  have cl := closed_feasible hk r (ha (R-1) (by omega))
  have off : ∀ e, e ∉ edges R → (K+w) e = 0 := by
    intro e he
    simp only [Pi.add_apply,ha R (by omega) e he,hc R c e he,zero_add]
  rw [total_cost_eq off]
  apply (price_le n w (vanish_sheet cl)).trans_eq
  apply sum_congr rfl
  intro e he
  have eq : candidate n w (sheet R (fun e => K e - baseCurrent n e)) e = (K+w) e := by
    rw [candidate,integrating cl e he,Pi.add_apply]
    ring
  rw [eq]

end RotorDual
end

noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

def chargeAll (n : ℕ) (w : Edge → ℤ) :=
  ∑ᶠ e : Edge, (2 * flow n e - bias e)*w e
def normAll (w : Edge → ℤ) := ∑ᶠ e : Edge, (w e ^ 2)

variable {n : ℕ} {R : ℤ} {K w : Edge → ℤ}

lemma charge_eq (n : ℕ) (h : ∀ e, e ∉ edges R → w e = 0) :
    chargeAll n w = linearCost R n w := by
  apply finsum_eq_sum_of_support_subset
  intro e hm
  by_contra no
  exact hm (by simp [h e no])

lemma norm_eq (h : ∀ e, e ∉ edges R → w e = 0) : normAll w = quad R w := by
  apply finsum_eq_sum_of_support_subset
  intro e hm
  by_contra no
  exact hm (by simp [h e no])

lemma competitor_lower (hk : Feasible n K) (hw : SmallEdge w) :
    E n + chargeAll n w - normAll w ≤ totalCost (K+w) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := competitor hk hw
  obtain ⟨f,hf⟩ := box_edge hw
  let R := max (max b d) f
  have h : max b d ≤ R := le_max_left _ _
  have a := hb R ((le_max_left _ _).trans h)
  have c := hd R ((le_max_right _ _).trans h)
  have v := hf R (le_max_right _ _)
  rw [total a,charge_eq n v,norm_eq v]
  have t := (abs_le.mp (response a w)).1
  rw [optimal a] at t
  omega

lemma competitor_upper (n : ℕ) (hw : SmallEdge w) :
    totalCost (flow n+w) = E n + chargeAll n w + normAll w := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨f,hf⟩ := box_edge hw
  let R := max b f
  have a := hb R (le_max_left _ _)
  have c := hf R (le_max_right _ _)
  have off : ∀ e, e ∉ edges R → (flow n+w) e = 0 := by
    intro e he
    have z : flow n e = 0 := outside (fits_support a) he
    simp [z,c e he]
  rw [total_cost_eq off,total a,charge_eq n c,norm_eq c]
  simp only [energy,linearCost,quad,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Pi.add_apply]
  ring

lemma attainable (n : ℕ) (hw : SmallEdge w) : minimumCost n w ∈ costs n w := by
  have lo : BddBelow (costs n w) := by
    refine ⟨E n + chargeAll n w - normAll w,?_⟩
    rintro _ ⟨K,hk,rfl⟩
    exact competitor_lower hk hw
  exact Int.csInf_mem ⟨_,flow n,feasible n,rfl⟩ lo

theorem response_all (n : ℕ) (hw : SmallEdge w) :
    |minimumCost n w - E n - chargeAll n w| ≤ normAll w := by
  have lo : E n + chargeAll n w - normAll w ∈ lowerBounds (costs n w) := by
    rintro _ ⟨K,hk,rfl⟩
    exact competitor_lower hk hw
  have up : minimumCost n w ≤ totalCost (flow n+w) :=
    csInf_le (s := costs n w) ⟨_,lo⟩ ⟨flow n,feasible n,rfl⟩
  rw [competitor_upper n hw] at up
  have le := lo (attainable n hw)
  rw [abs_le]
  omega

theorem minimum_eq (n : ℕ) : minimumCost n 0 = E n := by
  have h := response_all n (w := 0) ⟨∅,by simp⟩
  simpa [chargeAll,normAll,sub_eq_zero] using h

def marginal (n : ℕ) (m : ℤ) := minimumCost n (probe m) - minimumCost n 0

lemma small_probe (m : ℤ) : SmallEdge (probe m) := by
  refine ⟨{(true,m-1,0)},fun e he => ?_⟩
  have eq : e = (true,m-1,0) := by by_contra no; simp [probe,no] at he
  subst e
  simp

theorem all_sites (n : ℕ) (m : ℤ) :
    |marginal n m - 2*(c n m:ℤ)| ≤ 1 := by
  have h := response_all n (small_probe m)
  obtain ⟨B,hB⟩ := box_edge (small_probe m)
  let R := max B (|m|+1)
  have v := hB R (le_max_left _ _)
  have hR : |m|+1 ≤ R := le_max_right _ _
  have mE : (true,m-1,(0:ℤ)) ∈ edges R := by
    have x := le_abs_self m
    have y := neg_le_abs m
    simp [edges,hedges,vedges]
    omega
  have l : linearCost R n (probe m) = 2 * (c n m:ℤ) := by
    simp [linearCost,probe,mul_ite,mE,floor_flow,bias]
  have q : quad R (probe m) = 1 := by
    simp [quad,probe,ite_pow,mE]
  rw [charge_eq n v,norm_eq v,l,q] at h
  rw [marginal,minimum_eq]
  exact h

end RotorDual
end
end

-- Dipole comparison and pair probability. Credit: @kamn; selected lemmas with minor tactic edits.
-- Source: https://github.com/kamn/open-math-agents/blob/58691f0e066bffccc8d7a36db3dd319459a48da6/proofs/oeis-a402155.R1.H4.R1.H1.lean
namespace RotorSE
open OMA.S_oeis_a402155 RotorDepartures RotorStacks RotorOdometer RotorReturns

lemma dep_mono {s t : ℕ} (h : s ≤ t) (v : ℤ × ℤ) : dep s v ≤ dep t v := Nat.count_monotone _ h
lemma dep_inc {s t : ℕ} (h : s < t) {v : ℤ × ℤ} (hv : (st s).pos = v) : dep s v < dep t v :=
  (Nat.count_lt_count_succ_iff.mpr hv).trans_le (dep_mono h v)

lemma vacant (t : ℕ) (x y : ℤ) (hy : 1 ≤ y) (h : dep t (x,y) = 0)
    (hn : (st t).pos ≠ (x,y)) : dep t (x-1,y) ≤ 1 ∧ dep t (x,y+1) = 0 := by
  have eqn := conservation t x y
  have a : y ≠ 0 := by omega
  have b : y+1 ≠ 0 := by omega
  simp only [h,if_neg hn,add_zero,incoming,sent,a,b,if_false,exits] at eqn
  omega

lemma prior {t : ℕ} {v : ℤ × ℤ} (h : 0 < dep t v) : ∃ k < t, (st k).pos = v := by
  have h0 : dep 0 v = 0 := rfl
  obtain ⟨k,hk,hp⟩ := Nat.exists_of_count_lt_count (p:=fun k => (st k).pos=v)
    (show dep 0 v < dep t v by omega)
  exact ⟨k,hk.2,hp⟩

lemma after_south (k : ℕ) (x y : ℤ) (hy : y ≠ 0) (hp : (st k).pos=(x,y))
    (hz : dep k (x,y)=0) : (st (k+1)).pos = (x,y-1) := by
  have hr := phase_eq k (x,y) hy
  simp [next_eq,step,hp,hy,hr,hz,dir,sub_eq_add_neg]

lemma predecessor (k : ℕ) (x y : ℤ) (hy : 2 ≤ y) (hp : (st (k+1)).pos=(x,y)) :
    (st k).pos=(x,y-1) ∨ (st k).pos=(x+1,y) ∨
    ((st k).pos=(x-1,y) ∧ 0<dep k (x-1,y)) ∨ (st k).pos=(x,y+1) := by
  rw [next_eq] at hp
  by_cases hz : (st k).pos.2=0
  · simp [step,hz,Prod.ext_iff] at hp; omega
  simp only [step,hz,if_false] at hp
  have bound := Nat.mod_lt ((st k).rot (st k).pos) (by decide : 0<4)
  generalize he : (st k).rot (st k).pos % 4 = d at hp bound
  unfold dir at hp
  rw [he] at hp
  interval_cases d
  · right;right;right; simp [Prod.ext_iff] at hp ⊢; omega
  · right;right;left
    have west : (st k).pos=(x-1,y) := by simp [Prod.ext_iff] at hp ⊢; omega
    refine ⟨west,?_⟩
    rw [west,phase_eq k (x-1,y) (by change y ≠ 0; omega)] at he
    omega
  · left; simp [Prod.ext_iff] at hp ⊢; omega
  · right;left; simp [Prod.ext_iff] at hp ⊢; omega

/-- If the southeast neighbor has never departed, this is a first visit and
the site immediately south has already departed. -/
theorem entering (t : ℕ) : ∀ (x y : ℤ), 2 ≤ y → (st t).pos=(x,y) →
    dep t (x+1,y-1)=0 → dep t (x,y)=0 ∧ 0<dep t (x,y-1) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x y hy hp hj
    have vl := vacant t (x+1) (y-1) (by omega) hj
      (by rw [hp]; simp [Prod.ext_iff])
    simp only [add_sub_cancel_right,sub_add_cancel] at vl
    have fresh : dep t (x,y)=0 := by
      by_contra! nz
      obtain ⟨k,hkt,hk⟩ := prior (Nat.pos_of_ne_zero nz)
      have j0 : dep k (x+1,y-1)=0 := Nat.eq_zero_of_le_zero ((dep_mono hkt.le _).trans_eq hj)
      obtain ⟨old,hs⟩ := ih k hkt x y hy hk j0
      have down := after_south k x y (by omega) hk old
      have lt : k+1<t := by
        by_contra! hl; have eq : k+1=t := by omega
        rw [eq,hp] at down; simp [Prod.ext_iff] at down; omega
      have inc := dep_inc lt down
      have mono := dep_mono (Nat.le_succ k) (x,y-1)
      simp only [Nat.succ_eq_add_one] at mono
      omega
    refine ⟨fresh,?_⟩
    cases t with
    | zero => change (0,1)=(x,y) at hp; simp [Prod.ext_iff] at hp; omega
    | succ t =>
      have lt : t < t+1 := Nat.lt_succ_self t
      rcases predecessor t x y hy hp with south|east|⟨west,old⟩|north
      · have := dep_inc lt south; omega
      · have := dep_inc lt east; omega
      · by_contra! empty
        have eq : dep t (x,y-1)=0 := by have := dep_mono lt.le (x,y-1); omega
        have zz := ih t lt (x-1) y hy west (by simpa using eq)
        omega
      · have eq : dep t (x+1,y)=0 := by have := dep_mono lt.le (x+1,y); omega
        have zz := ih t lt x (y+1) (by omega) north (by simpa using eq)
        have := dep_mono lt.le (x,y)
        simp only [add_sub_cancel_right] at zz; omega

theorem southeast_at_stop (t : ℕ) (hb : (st t).pos.2=0)
    (x y : ℤ) (hy : 2≤y) (used : 0<dep t (x,y)) : 0<dep t (x+1,y-1) := by
  by_contra! hz
  have cap := vacant t (x+1) (y-1) (by omega) (by omega)
    (by intro eq; have z := congrArg Prod.snd eq; simp at z; omega)
  simp only [add_sub_cancel_right,sub_add_cancel] at cap
  obtain ⟨k,lt,atv⟩ := prior used
  have j0 : dep k (x+1,y-1)=0 := by have := dep_mono lt.le (x+1,y-1); omega
  obtain ⟨fresh,south⟩ := entering k x y hy atv j0
  have down := after_south k x y (by omega) atv fresh
  have strict : k+1<t := by
    by_contra! hh
    have eq : k+1=t := by omega
    rw [eq] at down; have z := congrArg Prod.snd down; simp at z; omega
  have inc := dep_inc strict down
  have mono := dep_mono (Nat.le_succ k) (x,y-1)
  simp only [Nat.succ_eq_add_one] at mono
  omega

theorem diagonal_landing (N : ℕ) (x y : ℤ) (hy : 1≤y) (hu : 0<odometer N (x,y)) :
    0<c N (x+y-1) := by
  have hn : N≠0 := by rintro rfl; simp [odometer,stopTime,dep] at hu
  have hb : (st (stopTime N)).pos.2=0 := by
    rw [stopTime,if_neg hn]; exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have go (k : ℕ) : ∀ z : ℤ, 0<odometer N (z,(k:ℤ)+1) → 0<c N (z+k) := by
    induction k with
    | zero =>
      intro z u; simp only [Nat.cast_zero,zero_add,add_zero] at *
      have cnt := count_eq N z
      change c N z = (odometer N (z,1)+3)/4 at cnt
      omega
    | succ k ih =>
      intro z u
      have here := southeast_at_stop (stopTime N) hb z ((k.succ:ℤ)+1) (by omega) u
      have step : 0<odometer N (z+1,(k:ℤ)+1) := by
        simpa only [odometer,Nat.cast_succ,add_sub_cancel_right] using here
      have ans := ih (z+1) step
      convert ans using 1; push_cast; ring
  have ans := go (y-1).toNat x (by simpa only [Int.toNat_of_nonneg (by omega : 0≤y-1),sub_add_cancel] using hu)
  simpa only [Int.toNat_of_nonneg (by omega : 0≤y-1),add_sub_assoc] using ans

end RotorSE

-- HarmonicCertificate

namespace RotorHarmonic
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer RotorStacks RotorReturns Finset

abbrev Site := ℤ × ℤ

def gain (h : Site → ℝ) (v : Site) (r : ℕ) : ℝ :=
  ∑ d ∈ range r, (h (v + dir d) - h v)

lemma gain_step (h : Site → ℝ) (v : Site) (u : ℕ) (hh : gain h v 4 = 0) :
    gain h v ((u+1)%4) = gain h v (u%4) + (h (v + dir (u%4)) - h v) := by
  have hu := Nat.mod_lt u (by decide : 0<4)
  have next : ∀ d, gain h v (d+1) = gain h v d + (h (v + dir d) - h v) :=
    fun d => Finset.sum_range_succ _ _
  interval_cases e : u%4 <;> simp only [show (u+1)%4 = (u%4+1)%4 by omega,e] <;> norm_num
  all_goals first | exact next _ | simpa [gain] using (hh.symm.trans (next 3))

def score (h : Site → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, if (st t).pos.2=0 then h (st t).pos - h (0,1) else 0

theorem running_balance (h : Site → ℝ) (V : Finset Site) (T : ℕ)
    (harm : ∀ v ∈ V, gain h v 4 = 0)
    (inside : ∀ t < T, (st t).pos.2 ≠ 0 → (st t).pos ∈ V)
    (interior : ∀ v ∈ V, v.2 ≠ 0) :
    (∑ v ∈ V, gain h v (dep T v % 4)) + h (0,1) = score h T + h (st T).pos := by
  induction T with
  | zero =>
    have hz (v : Site) : dep 0 v = 0 := rfl
    simp [hz,gain,score,st,init]
  | succ t ih =>
    have before := ih (fun u hu => inside u (by omega))
    have hd (v : Site) : dep (t+1) v = dep t v + if (st t).pos = v then 1 else 0 :=
      Nat.count_succ _ _
    have hs : score h (t+1) = score h t +
        (if (st t).pos.2 = 0 then h (st t).pos - h (0,1) else 0) := sum_range_succ _ _
    by_cases hb : (st t).pos.2=0
    · have same : ∀ v ∈ V, dep (t+1) v = dep t v := by
        intro v hv
        have ne : (st t).pos ≠ v := by rintro rfl; exact interior _ hv hb
        simp [hd,ne]
      simp only [hs,hb,if_true,next_eq,step]
      have sum_eq : (∑ v ∈ V, gain h v (dep (t+1) v%4)) =
          ∑ v ∈ V, gain h v (dep t v%4) := sum_congr rfl (fun v hv => by rw [same v hv])
      linarith
    · have hv := inside t (Nat.lt_succ_self t) hb
      let p := (st t).pos
      let delta := h (p + dir (dep t p % 4)) - h p
      have local_eq (v : Site) (vm : v ∈ V) :
          gain h v (dep (t+1) v %4) = gain h v (dep t v%4) + (if v=p then delta else 0) := by
        by_cases eq : v=p
        · subst v; simp [hd,p,delta,gain_step h _ _ (harm _ vm)]
        · have ne : (st t).pos ≠ v := Ne.symm eq
          simp [hd,ne,eq]
      have update := sum_congr (s₁:=V) (s₂:=V) rfl local_eq
      have vp : p ∈ V := hv
      simp only [sum_add_distrib] at update
      simp [vp] at update
      have ph := phase_eq t (st t).pos hb
      simp only [hs,hb,if_false,add_zero,next_eq,step,ph]
      dsimp [delta,p] at update
      linarith


lemma score_prefix (h : Site → ℝ) (T : ℕ) :
    score h T = ∑ i ∈ Icc 1 (visits T), (h (a i,0) - h (0,1)) := by
  induction T with
  | zero => simp [score,visits]
  | succ t ih =>
    have inc : visits (t+1) = visits t + (if (st t).pos.2=0 then 1 else 0) := Nat.count_succ _ _
    have hs : score h (t+1) = score h t +
        (if (st t).pos.2 = 0 then h (st t).pos - h (0,1) else 0) := sum_range_succ _ _
    by_cases hb : (st t).pos.2=0
    · rw [inc,if_pos hb,hs,if_pos hb,ih,sum_Icc_succ_top (by omega),term_of_hit t hb]
      rw [← hb]
    · simp [hs,inc,hb,ih]

theorem completed_balance (h : Site → ℝ) (V : Finset Site) (N : ℕ) (hn : N ≠ 0)
    (harm : ∀ v ∈ V, gain h v 4 = 0)
    (inside : ∀ t < stopTime N, (st t).pos.2 ≠ 0 → (st t).pos ∈ V)
    (interior : ∀ v ∈ V, v.2 ≠ 0) :
    (∑ v ∈ V, gain h v (odometer N v % 4)) =
      ∑ i ∈ Icc 1 N, (h (a i,0) - h (0,1)) := by
  have hr := running_balance h V (stopTime N) harm inside interior
  have hb : (st (stopTime N)).pos.2=0 := by
    rw [stopTime,if_neg hn]; exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have hs : score h (stopTime N+1) = score h (stopTime N) +
      (h (st (stopTime N)).pos - h (0,1)) := by simp [score,sum_range_succ,hb]
  have sp := score_prefix h (stopTime N+1)
  rw [visits_stop N hn] at sp
  rw [← sp,hs]
  unfold odometer
  linarith

end RotorHarmonic

-- TwoSites

namespace RotorTwoSites
open OMA.S_oeis_a402155 Real intervalIntegral Set

lemma weighted_arc : (∫ u in (0:ℝ)..1, u^2 * √(2-u^2)) = π/8 := by
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : √2 * sin (π/4) = 1 := by rw [sin_pi_div_four]; nlinarith
  have h := integral_comp_mul_deriv (a := (0:ℝ)) (b := π/4)
    (f := fun t : ℝ => √2 * sin t) (f' := fun t : ℝ => √2 * cos t)
    (g := fun u : ℝ => u^2 * √(2-u^2)) (fun t _ => (hasDerivAt_sin t).const_mul _)
    (by fun_prop) (by fun_prop)
  simp only [sin_zero,mul_zero,he] at h
  rw [← h]
  calc
    _ = ∫ t in (0:ℝ)..π/4, 4 * (sin t ^ 2 * cos t ^ 2) := by
      apply integral_congr; intro t ht
      rw [uIcc_of_le (by positivity : 0 ≤ π/4)] at ht
      have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
      have rad : 2-(√2*sin t)^2 = (√2*cos t)^2 := by
        rw [mul_pow,mul_pow,hs]; nlinarith [sin_sq_add_cos_sq t]
      simp only [Function.comp_apply,rad,sqrt_sq (mul_nonneg (sqrt_nonneg _) hc)]
      rw [mul_pow,hs]
      nlinarith [show (√2 * cos t)^2 = 2*cos t^2 by rw [mul_pow,hs],
        show (√2)^2*(sin t)^2*(cos t)^2 = 2*(sin t)^2*(cos t)^2 by rw [hs]]
    _ = _ := by rw [integral_const_mul,integral_sin_sq_mul_cos_sq,show 4*(π/4)=π by ring]; simp; ring

lemma weighted_radical : (∫ t in (0:ℝ)..π, (1+cos t)*√((2-cos t)^2-1)) = π := by
  have subst := integral_comp_mul_deriv (a := (0:ℝ)) (b := π)
    (f := fun t : ℝ => cos (t/2)) (f' := fun t => -(sin (t/2))/2)
    (g := fun u : ℝ => u^2 * √(2-u^2)) (fun t _ => by
      convert ((hasDerivAt_id t).div_const 2).cos using 1 <;> simp; ring)
    (by fun_prop) (by fun_prop)
  simp only [zero_div,cos_zero,cos_pi_div_two] at subst
  rw [integral_symm (a := (0:ℝ)) (b := 1),weighted_arc] at subst
  calc
    _ = ∫ t in (0:ℝ)..π, (-8) * ((cos (t/2)^2 * √(2-cos (t/2)^2)) * (-(sin (t/2))/2)) := by
      apply integral_congr; intro t ht
      rw [uIcc_of_le pi_pos.le] at ht
      have hs := sin_nonneg_of_mem_Icc (x := t/2) ⟨by linarith [ht.1],by linarith [ht.2,pi_pos]⟩
      have hd := cos_two_mul (t/2)
      rw [show 2*(t/2)=t by ring] at hd
      have half : cos t = 1-2*sin (t/2)^2 := by nlinarith [sin_sq_add_cos_sq (t/2)]
      have rad : (2-cos t)^2-1 = (2*sin (t/2))^2 * (2-cos (t/2)^2) := by
        rw [half,show 2-cos (t/2)^2=1+sin (t/2)^2 by linarith [sin_sq_add_cos_sq (t/2)]]
        ring
      dsimp only
      rw [rad,sqrt_mul (by positivity),sqrt_sq (by positivity),hd]
      ring
    _ = _ := by rw [integral_const_mul]; simp only [Function.comp_apply] at subst; linarith

theorem pair_probability : q 0 + q 1 = 1/2 := by
  simp only [q,Int.cast_zero,zero_mul,cos_zero,mul_one,Int.cast_one,one_mul,← mul_add]
  rw [← integral_add]
  · have eqn : (fun t : ℝ => (2 - cos t - √((2 - cos t)^2 - 1)) +
        (2 - cos t - √((2 - cos t)^2 - 1)) * cos t) =
      fun t : ℝ => ((2 + cos t) - cos t^2) - (1+cos t)*√((2-cos t)^2-1) := by
        funext; ring
    rw [eqn,integral_sub,integral_sub,integral_add,integral_cos_sq,integral_cos,integral_const,weighted_radical]
    · simp; field_simp [pi_ne_zero]; ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  all_goals apply Continuous.intervalIntegrable; fun_prop

noncomputable def err (N : ℕ) (m : ℤ) : ℝ := (c N m : ℝ) - N * q m
end RotorTwoSites
-- DipoleTransfer
namespace RotorDipoleTransfer
open OMA.S_oeis_a402155 RotorHarmonic RotorStacks RotorOdometer RotorDepartures Finset

/-- Harmonic tests with summable rotor gains give uniform deterministic discrepancies. -/
theorem summable_gain (h : Site → ℝ) (W : Site → ℝ) (weight : Summable W)
    (nonneg : ∀ v, 0 ≤ W v)
    (harm : ∀ v : Site, 0 < v.2 → gain h v 4=0)
    (bound : ∀ v : Site, 0 < v.2 → ∀ r < 4, |gain h v r| ≤ W v) (N : ℕ) :
    |∑ i ∈ Icc 1 N, (h (a i,0)-h (0,1))| ≤ ∑' v, W v := by
  classical
  by_cases hz : N=0
  · subst N; simpa using tsum_nonneg nonneg
  let V := (((range (stopTime N)).image (fun t => (st t).pos)).filter (fun v => v.2≠0))
  have pos (v : Site) (hv : v∈V) : 0<v.2 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    exact lt_of_le_of_ne (height_nonneg t) (Ne.symm hn)
  have eq := completed_balance h V N hz (fun v hv => harm v (pos v hv))
    (fun t ht ne => mem_filter.mpr ⟨mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩,ne⟩)
    (fun v hv => (mem_filter.mp hv).2)
  rw [← eq]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun v hv =>
    bound v (pos v hv) _ (Nat.mod_lt _ (by decide)))).trans
    (weight.sum_le_tsum V (fun v _ => nonneg v)))

def siteIndicator (j x : ℤ) : ℝ := if x=j then 1 else 0

lemma indicator_count (N : ℕ) (j : ℤ) :
    (∑ i ∈ Icc 1 N, siteIndicator j (a i)) = c N j := by
  classical
  simp [siteIndicator,c,Finset.sum_boole]

structure Witness (j : ℤ) where
  potential : Site → ℝ
  majorant : Site → ℝ
  summable : Summable majorant
  nonneg : ∀ v, 0 ≤ majorant v
  harmonic : ∀ v, 0 < v.2 → gain potential v 4=0
  bound : ∀ v, 0 < v.2 → ∀ r < 4, |gain potential v r| ≤ majorant v
  floor : ∀ x, potential (x,0) = siteIndicator j x-siteIndicator 0 x
  source : potential (0,1)=q j-q 0

theorem error_difference {j : ℤ} (w : Witness j) (N : ℕ) :
    |RotorTwoSites.err N j-RotorTwoSites.err N 0| ≤ ∑' v, w.majorant v := by
  have h := summable_gain w.potential w.majorant w.summable w.nonneg w.harmonic w.bound N
  simp only [w.floor,w.source,sum_sub_distrib,indicator_count,sum_const,nsmul_eq_mul] at h
  have card : (Icc 1 N).card=N := by simp
  rw [card] at h
  convert h using 2; unfold RotorTwoSites.err; ring

end RotorDipoleTransfer

-- DipoleKernel
namespace RotorDipoleKernel
open OMA.S_oeis_a402155 Real intervalIntegral Finset RotorHarmonic RotorDipoleTransfer

noncomputable def rad (t : ℝ) := 2-cos t-√((2-cos t)^2-1)
noncomputable def integrand (x : ℤ) (y : ℕ) (t : ℝ) := rad t^y*cos (x*t)
noncomputable def P (x : ℤ) (y : ℕ) := (1/π)*(∫ t in (0:ℝ)..π, integrand x y t)
noncomputable def dipole (j : ℤ) (v : Site) := P (v.1-j) v.2.toNat-P v.1 v.2.toNat

theorem row_zero (x : ℤ) : P x 0 = siteIndicator 0 x := by
  by_cases hx : x=0
  · subst x; simp [P,integrand,siteIndicator,Real.pi_ne_zero]
  have hxr : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  simp only [P,integrand,pow_zero,one_mul,siteIndicator,if_neg hx]
  rw [intervalIntegral.integral_comp_mul_left _ hxr,integral_cos]
  simp [Real.sin_int_mul_pi]

theorem row_one (x : ℤ) : P x 1=q x := by simp [P,integrand,q,rad]
lemma reflect (x : ℤ) (y : ℕ) : P (-x) y=P x y := by simp [P,integrand,neg_mul]
theorem dipole_floor (j x : ℤ) : dipole j (x,0)=siteIndicator j x-siteIndicator 0 x := by
  simp [dipole,row_zero,siteIndicator,sub_eq_zero]
theorem dipole_source (j : ℤ) : dipole j (0,1)=q j-q 0 := by
  simp [dipole,row_one,q,neg_mul]

lemma char_eq (t : ℝ) : rad t^2-2*(2-cos t)*rad t+1=0 := by
  have low : 1 ≤ 2-cos t := by linarith [cos_le_one t]
  have root := Real.sq_sqrt (show 0 ≤ (2-cos t)^2-1 by nlinarith)
  unfold rad
  nlinarith

lemma kernel_eq (x : ℤ) (y : ℕ) (t : ℝ) :
    integrand x y t + integrand x (y+2) t + integrand (x-1) (y+1) t +
      integrand (x+1) (y+1) t = 4*integrand x (y+1) t := by
  have h := congrArg (fun z : ℝ => z*(rad t^y*cos ((x:ℝ)*t))) (char_eq t)
  simp only [integrand,Int.cast_sub,Int.cast_add,Int.cast_one,sub_mul,add_mul,one_mul,
    cos_sub,cos_add,pow_succ] at *
  linarith [h]

theorem harmonic_row (x : ℤ) (y : ℕ) :
    P x y + P x (y+2) + P (x-1) (y+1) + P (x+1) (y+1) = 4*P x (y+1) := by
  have hi (a : ℤ) (b : ℕ) : IntervalIntegrable (integrand a b) MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold integrand rad
    fun_prop
  have h := integral_congr (μ:=MeasureTheory.volume) (a:=0) (b:=π) (fun t _ => kernel_eq x y t)
  simp only [integral_add (hi _ _) (hi _ _),integral_add ((hi _ _).add (hi _ _)) (hi _ _),
    integral_add (((hi _ _).add (hi _ _)).add (hi _ _)) (hi _ _), integral_const_mul] at h
  unfold P
  linear_combination (1/π)*h

theorem dipole_harmonic (j : ℤ) (v : Site) (pos : 0 < v.2) : gain (dipole j) v 4=0 := by
  rcases v with ⟨x,y⟩
  let k := (y-1).toNat
  have ey : y.toNat=k+1 := by dsimp [k]; change 0<y at pos; omega
  have ey' : (y+1).toNat=k+2 := by dsimp [k]; change 0<y at pos; omega
  have h1 := harmonic_row (x-j) k
  have h2 := harmonic_row x k
  simp [gain,Finset.sum_range_succ,dir,dipole,ey,ey', show y+(-1)=y-1 by ring]
  ring_nf at *
  linarith

noncomputable def envelope (j : ℤ) (v : Site) : ℝ :=
  if 0 < v.2 then ∑ r : Fin 4, |gain (dipole j) v r| else 0

theorem envelope_nonneg (j : ℤ) (v : Site) : 0 ≤ envelope j v := by
  unfold envelope
  split_ifs <;> positivity

theorem envelope_bound (j : ℤ) (v : Site) (hv : 0<v.2) (r : ℕ) (hr : r<4) :
    |gain (dipole j) v r| ≤ envelope j v := by
  rw [envelope,if_pos hv]
  exact single_le_sum (f:=fun s : Fin 4 => |gain (dipole j) v s|)
    (fun _ _ => abs_nonneg _) (mem_univ (⟨r,hr⟩:Fin 4))

noncomputable def witness (j : ℤ) (h : Summable (envelope j)) : Witness j where
  potential := dipole j
  majorant := envelope j
  summable := h
  nonneg := envelope_nonneg j
  harmonic := dipole_harmonic j
  bound := envelope_bound j
  floor := dipole_floor j
  source := dipole_source j

end RotorDipoleKernel

-- DipoleBoundsDefs

namespace RotorDipoleBounds
open Real Set

noncomputable def lam (t : ℝ) := 2*arsinh (sin (t/2))
noncomputable def radPos (t : ℝ) := exp (-lam t)
noncomputable def amp (horizontal : Bool) (t : ℝ) := if horizontal then 2*(cos t-1) else 2*sin (t/2)*(1-radPos t)
noncomputable def filter (h : Bool) (k : ℕ) (t : ℝ) := amp h t * exp (-(k:ℝ)*lam t)

lemma lam_smooth : ContDiff ℝ ⊤ lam := by unfold lam; fun_prop
lemma radPos_smooth : ContDiff ℝ ⊤ radPos := by unfold radPos; exact lam_smooth.neg.exp
lemma amp_smooth (h : Bool) : ContDiff ℝ ⊤ (amp h) := by
  have := radPos_smooth
  cases h <;> unfold amp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

lemma filter_smooth (h : Bool) (k : ℕ) : ContDiff ℝ ⊤ (filter h k) := by
  unfold filter; have := lam_smooth; have := amp_smooth h; fun_prop

theorem radPos_eq {t : ℝ} (ht : t ∈ Icc 0 π) : radPos t = RotorDipoleKernel.rad t := by
  let s := sin (t/2)
  have hn : 0 ≤ s := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2,pi_pos])
  have co : cos t = 1-2*s^2 := by
    have h := cos_two_mul' (t/2)
    rw [show 2*(t/2)=t by ring] at h
    dsimp [s]; linarith [sin_sq_add_cos_sq (t/2)]
  have sq := sq_sqrt (show 0≤1+s^2 by positivity)
  have sqrtEq : √((2-cos t)^2-1) = 2*s*√(1+s^2) := by
    rw [co]
    have eq : (2-(1-2*s^2))^2-1 = (2*s*√(1+s^2))^2 := by
      rw [mul_pow,sq]; ring
    rw [eq,sqrt_sq (by positivity)]
  unfold radPos lam RotorDipoleKernel.rad
  rw [show -(2*arsinh (sin (t/2))) = arsinh (-s)+arsinh (-s) by rw [arsinh_neg]; dsimp [s]; ring]
  rw [Real.exp_add,exp_arsinh,sqrtEq,co,neg_sq]
  nlinarith

theorem filter_eq (h : Bool) (k : ℕ) {t : ℝ} (ht : t∈Icc 0 π) :
    filter h k t = (if h then 2*(cos t-1) else 2*sin (t/2)*(1-RotorDipoleKernel.rad t)) *
      RotorDipoleKernel.rad t ^ k := by
  simp only [filter,amp,← radPos_eq ht]
  rw [show -(k:ℝ)*lam t=(k:ℝ)*(-lam t) by ring,exp_nat_mul]
  rfl

lemma lam_hd (t : ℝ) : HasDerivAt lam (cos (t/2)/√(1+sin (t/2)^2)) t := by
  have h := ((hasDerivAt_arsinh _).comp t ((hasDerivAt_sin _).comp t ((hasDerivAt_id t).div_const 2))).const_mul 2
  convert! h using 1; dsimp [lam,Function.comp_def]; ring

@[simp] theorem lam_zero : lam 0=0 := by simp [lam]
@[simp] theorem radPos_zero : radPos 0=1 := by simp [radPos]
@[simp] theorem amp_zero (h : Bool) : amp h 0=0 := by cases h <;> simp [amp]

theorem amp_hd_zero (h : Bool) : HasDerivAt (amp h) 0 0 := by
  have hr := (radPos_smooth.differentiable (by decide) 0).hasDerivAt
  cases h
  · have hh := (((hasDerivAt_sin _).comp 0 ((hasDerivAt_id (0:ℝ)).div_const 2)).const_mul 2).mul
       ((hasDerivAt_const 0 (1:ℝ)).sub hr)
    simpa [amp,Function.comp_def] using! hh
  · simpa [amp] using! (((hasDerivAt_cos (0:ℝ)).sub_const 1).const_mul 2)

theorem amp_hd_pi (h : Bool) : HasDerivAt (amp h) 0 π := by
  have hr : HasDerivAt radPos 0 π := by simpa [radPos] using! (lam_hd π).neg.exp
  cases h
  · have hh := (((hasDerivAt_sin _).comp π ((hasDerivAt_id π).div_const 2)).const_mul 2).mul
       ((hasDerivAt_const π (1:ℝ)).sub hr)
    simpa [amp,Function.comp_def] using! hh
  · simpa [amp] using! (((hasDerivAt_cos π).sub_const 1).const_mul 2)

theorem filter_hd_pi (h : Bool) (k : ℕ) : HasDerivAt (filter h k) 0 π := by
  unfold filter
  simpa only [mul_zero,zero_mul,zero_div,neg_zero,add_zero,zero_add,Real.cos_pi_div_two,Real.cos_zero,Real.sin_zero,amp_zero] using! (amp_hd_pi h).mul (((lam_hd π).const_mul (-(k:ℝ))).exp)

theorem filter_hd_zero (h : Bool) (k : ℕ) : HasDerivAt (filter h k) 0 0 := by
  unfold filter
  simpa only [mul_zero,zero_mul,zero_div,neg_zero,add_zero,zero_add,Real.cos_pi_div_two,Real.cos_zero,Real.sin_zero,amp_zero] using! (amp_hd_zero h).mul (((lam_hd 0).const_mul (-(k:ℝ))).exp)

end RotorDipoleBounds

-- DipoleIBP

namespace RotorDipoleIBP
open Real intervalIntegral

theorem integral_product_bound (f u : ℝ → ℝ) (hf : Continuous f) (hu : Continuous u)
    (h : ∀ t, |u t| ≤ 1) :
    |∫ t in (0:ℝ)..π, f t*u t| ≤ ∫ t in (0:ℝ)..π, |f t| := by
  refine (abs_integral_le_integral_abs pi_pos.le).trans ?_
  apply integral_mono_on pi_pos.le ((hf.mul hu).abs.intervalIntegrable ..)
    (hf.abs.intervalIntegrable ..)
  intro t _
  change |f t*u t| ≤ _
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (h t) (abs_nonneg (f t))

theorem wave_bound (f f₁ f₂ u u₁ : ℝ → ℝ) (ω : ℝ)
    (df : ∀ t, HasDerivAt f (f₁ t) t) (df₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (du : ∀ t, HasDerivAt u (u₁ t) t) (du₁ : ∀ t, HasDerivAt u₁ (-(ω^2)*u t) t)
    (cf₂ : Continuous f₂) (hu : ∀ t, |u t| ≤ 1)
    (endpoints : f₁ π*u π - f π*u₁ π = f₁ 0*u 0 - f 0*u₁ 0) :
    ω^2 * |∫ t in (0:ℝ)..π, f t*u t| ≤ ∫ t in (0:ℝ)..π, |f₂ t| := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (df t).continuousAt)
  have cu : Continuous u := continuous_iff_continuousAt.mpr (fun t => (du t).continuousAt)
  have dw (t : ℝ) : HasDerivAt (fun z => f₁ z * u z - f z * u₁ z)
      (f₂ t*u t + ω^2*(f t*u t)) t := by
    rw [show f₂ t*u t + ω^2*(f t*u t) = f₂ t*u t+f₁ t*u₁ t-(f₁ t*u₁ t+f t*(-ω^2*u t)) by ring]
    exact ((df₁ t).mul (du t)).sub ((df t).mul (du₁ t))
  have eq := integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun t _ => dw t)
    (((cf₂.mul cu).add (continuous_const.mul (cf.mul cu))).intervalIntegrable ..)
  have ia : IntervalIntegrable (fun t => f₂ t*u t) MeasureTheory.volume 0 π := (cf₂.mul cu).intervalIntegrable ..
  have ib : IntervalIntegrable (fun t => ω^2*(f t*u t)) MeasureTheory.volume 0 π := (continuous_const.mul (cf.mul cu)).intervalIntegrable ..
  rw [intervalIntegral.integral_add ia ib, intervalIntegral.integral_const_mul, endpoints, sub_self] at eq
  have id : ω^2 * (∫ t in (0:ℝ)..π, f t*u t) = -(∫ t in (0:ℝ)..π, f₂ t*u t) := by linarith
  rw [←abs_of_nonneg (sq_nonneg ω), ← abs_mul, id, abs_neg]
  exact integral_product_bound f₂ u cf₂ cu hu

theorem cosine_bound (f f₁ f₂ : ℝ → ℝ) (x : ℤ)
    (df : ∀ t, HasDerivAt f (f₁ t) t) (df₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (cf₂ : Continuous f₂) (left : f₁ 0=0) (right : f₁ π=0) :
    (x:ℝ)^2 * |∫ t in (0:ℝ)..π, f t*cos ((x:ℝ)*t)| ≤ ∫ t in (0:ℝ)..π, |f₂ t| := by
  let u₁ := fun t : ℝ => -(x:ℝ)*sin ((x:ℝ)*t)
  have lin (t : ℝ) : HasDerivAt (fun z : ℝ => (x:ℝ)*z) (x:ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (x:ℝ)
  apply wave_bound f f₁ f₂ _ u₁ (x:ℝ) df df₁
  · intro t
    simpa [u₁,mul_comm] using (lin t).cos
  · intro t
    change HasDerivAt (fun z => -(x:ℝ)*sin ((x:ℝ)*z)) _ t
    rw [show -(x:ℝ)^2*cos ((x:ℝ)*t) = -(x:ℝ)*(cos ((x:ℝ)*t)*(x:ℝ)) by ring]
    exact (lin t).sin.const_mul _
  · exact cf₂
  · exact fun _ => abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  · simp [u₁,left,right,sin_int_mul_pi]

theorem sine_bound (f f₁ f₂ : ℝ → ℝ) (x : ℤ)
    (df : ∀ t, HasDerivAt f (f₁ t) t) (df₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (cf₂ : Continuous f₂) (left : f 0=0) (right : f₁ π=0) :
    ((x:ℝ)-1/2)^2 * |∫ t in (0:ℝ)..π, f t*sin (((x:ℝ)-1/2)*t)| ≤ ∫ t in (0:ℝ)..π, |f₂ t| := by
  let ω : ℝ := (x:ℝ)-1/2
  let u₁ := fun t : ℝ => ω*cos (ω*t)
  have lin (t : ℝ) : HasDerivAt (fun z : ℝ => ω*z) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  apply wave_bound f f₁ f₂ _ u₁ ω df df₁
  · intro t
    change HasDerivAt (fun z => sin (ω*z)) (ω*cos (ω*t)) t
    simpa only [mul_comm ω (cos _)] using (lin t).sin
  · intro t
    change HasDerivAt (fun z => ω*cos (ω*z)) (-ω^2*sin (ω*t)) t
    rw [show -ω^2*sin (ω*t) = ω*(-sin (ω*t)*ω) by ring]
    exact (lin t).cos.const_mul _
  · exact cf₂
  · exact fun _ => abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
  · have h : cos (ω*π)=0 := by
      change cos (((x:ℝ)-1/2)*π)=0
      rw [show ((x:ℝ)-1/2)*π=(x:ℝ)*π-π/2 by ring,cos_int_mul_pi_sub,cos_pi_div_two,mul_zero]
    simp [u₁,right,left,h]

end RotorDipoleIBP

-- DipoleFourier

namespace RotorDipoleFourier
open Real intervalIntegral RotorDipoleKernel RotorHarmonic RotorDipoleBounds

noncomputable def edge (h : Bool) (x : ℤ) (k : ℕ) : ℝ :=
  (1/π) * ∫ t in (0:ℝ)..π, filter h k t *
    (if h then cos ((x:ℝ)*t) else sin (((x:ℝ)-1/2)*t))

private theorem ic (x : ℤ) (y : ℕ) : IntervalIntegrable (integrand x y) MeasureTheory.volume 0 π := by
  apply Continuous.intervalIntegrable
  unfold integrand rad
  fun_prop

theorem horizontal (x : ℤ) (k : ℕ) :
    (P (x-1) k - P x k) - (P x k - P (x+1) k) = edge true x k := by
  have ident (t : ℝ) (ht : t ∈ Set.uIcc 0 π) :
      (integrand (x-1) k t - integrand x k t) - (integrand x k t - integrand (x+1) k t) =
        filter true k t * cos ((x:ℝ)*t) := by
    rw [filter_eq true k (by simpa [Set.uIcc_of_le pi_pos.le] using ht)]
    simp only [integrand,Int.cast_sub,Int.cast_add,Int.cast_one,sub_mul,add_mul,one_mul,
      cos_sub,cos_add,↓reduceIte]
    ring
  have eq := integral_congr (μ:=MeasureTheory.volume) ident
  rw [integral_sub ((ic _ _).sub (ic _ _)) ((ic _ _).sub (ic _ _)),
    integral_sub (ic _ _) (ic _ _),integral_sub (ic _ _) (ic _ _)] at eq
  simp only [edge,P,↓reduceIte]
  linear_combination (1/π)*eq

theorem south (x : ℤ) (k : ℕ) :
    (P (x-1) k - P x k) - (P (x-1) (k+1) - P x (k+1)) = edge false x k := by
  have ident (t : ℝ) (ht : t ∈ Set.uIcc 0 π) :
      (integrand (x-1) k t - integrand x k t) -
        (integrand (x-1) (k+1) t - integrand x (k+1) t) =
        filter false k t * sin (((x:ℝ)-1/2)*t) := by
    rw [filter_eq false k (by simpa [Set.uIcc_of_le pi_pos.le] using ht)]
    have trig : cos (((x:ℝ)-1)*t) - cos ((x:ℝ)*t) =
          2*sin (t/2)*sin (((x:ℝ)-1/2)*t) := by
      rw [cos_sub_cos,show (((x:ℝ)-1)*t+(x:ℝ)*t)/2=((x:ℝ)-1/2)*t by ring,
        show (((x:ℝ)-1)*t-(x:ℝ)*t)/2=-(t/2) by ring,sin_neg]
      ring
    simp only [integrand,Int.cast_sub,Int.cast_one,pow_succ,Bool.false_eq_true,↓reduceIte]
    linear_combination (rad t^k*(1-rad t))*trig
  have eq := integral_congr (μ:=MeasureTheory.volume) ident
  rw [integral_sub ((ic _ _).sub (ic _ _)) ((ic _ _).sub (ic _ _)),
    integral_sub (ic _ _) (ic _ _),integral_sub (ic _ _) (ic _ _)] at eq
  simp only [edge,P,Bool.false_eq_true,↓reduceIte]
  linear_combination (1/π)*eq

theorem residuals (x y : ℤ) (pos : 0<y) :
    let v : Site := (x,y)
    let k := (y-1).toNat
    gain (dipole 1) v 1 = edge false x k ∧
    gain (dipole 1) v 2 = edge false x k - edge true x (k+1) ∧
    gain (dipole 1) v 3 = -edge true (x-1) (k+1) := by
  let k := (y-1).toNat
  have ey : y.toNat=k+1 := by dsimp [k]; omega
  have hs := south x k
  have he := horizontal x (k+1)
  have hw := horizontal (x-1) (k+1)
  simp only [sub_add_cancel] at hw
  have harmonic := dipole_harmonic 1 (x,y) pos
  simp only
  change _ = edge false x k ∧ _ = edge false x k - edge true x (k+1) ∧ _ = -edge true (x-1) (k+1)
  simp [gain,Finset.sum_range_succ,OMA.S_oeis_a402155.dir,dipole,ey,
    show y+(-1)=y-1 by ring,show x+(-1)=x-1 by ring,show x+1-1=x by ring] at harmonic ⊢
  change P (x-1) k-P x k-(P (x-1) (k+1)-P x (k+1))=_ at hs
  dsimp only [k] at *
  constructor
  · linarith
  constructor <;> linarith

end RotorDipoleFourier

-- DipoleSeries

namespace RotorDipoleSeries
open Real RotorHarmonic RotorDipoleKernel

noncomputable def weight (v : Site) : ℝ :=
  (1 / |(v.1:ℝ)+1/2| ^ (3/2:ℝ)) * (1 / |(v.2:ℝ)| ^ (3/2:ℝ))

theorem weight_summable : Summable weight := by
  have h := (Real.summable_one_div_int_add_rpow (1/2) (3/2)).2 (by norm_num)
  have k := (Real.summable_one_div_int_add_rpow 0 (3/2)).2 (by norm_num)
  simp only [add_zero] at k
  exact h.mul_of_nonneg k (fun _ => by positivity) (fun _ => by positivity)

theorem interpolate {u X Y C : ℝ} (hu : 0 ≤ u) (hx : 0<X) (hy : 0<Y) (hc : 0≤C)
    (a : u*Y^3 ≤ C) (b : u*Y*X^2 ≤ C) :
    u ≤ C * (1/X^(3/2:ℝ)) * (1/Y^(3/2:ℝ)) := by
  have ax : 0 ≤ u * Y^3 := by positivity
  have bx : 0 ≤ u * Y * X^2 := by positivity
  have prod := mul_le_mul a (pow_le_pow_left₀ bx b 3) (pow_nonneg bx 3) hc
  have rx : (X^(3/2:ℝ))^4=X^6 := by
    rw [←rpow_mul_natCast hx.le]; norm_num
  have ry : (Y^(3/2:ℝ))^4=Y^6 := by
    rw [←rpow_mul_natCast hy.le]; norm_num
  have h4 : (u*X^(3/2:ℝ)*Y^(3/2:ℝ))^4 ≤ C^4 := by
    simp only [mul_pow,rx,ry]
    linarith only [show u*Y^3*(u*Y*X^2)^3 ≤ C*C^3 from prod]
  have bound : u*X^(3/2:ℝ)*Y^(3/2:ℝ) ≤ C := by
    by_contra! contra
    exact (not_lt_of_ge h4) (pow_lt_pow_left₀ contra hc (by decide : (4:ℕ)≠0))
  have Xp : 0<X^(3/2:ℝ) := rpow_pos_of_pos hx _
  have Yp : 0<Y^(3/2:ℝ) := rpow_pos_of_pos hy _
  rw [mul_one_div, mul_one_div, le_div_iff₀ Yp, le_div_iff₀ Xp]
  linarith only [bound]

theorem pointwise {u x y ω C : ℝ} (hu : 0≤u) (hy : 1≤y) (hc : 0≤C)
    (hx : 0 < |x+1/2|) (freq : (x+1/2)^2 ≤ 8*(1+ω^2))
    (raw : u*y^3 ≤ C) (osc : u*y*ω^2 ≤ C) :
    u ≤ (16*C)*(1 / |x+1/2|^(3/2:ℝ))*(1/y^(3/2:ℝ)) := by
  apply interpolate hu hx (by linarith) (by positivity)
  · linarith
  · have uy : u*y ≤ C := by
      apply le_trans _ raw
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y-1), mul_nonneg (by nlinarith : 0≤y^2-1) (by linarith : 0≤y)]) hu
    rw [sq_abs]
    have e := mul_le_mul_of_nonneg_left freq (mul_nonneg hu (by linarith : 0≤y))
    linarith only [e,uy,osc]

theorem half_nonzero (x : ℤ) : 0 < |(x:ℝ)+1/2| := by
  apply abs_pos.mpr
  intro e
  have z : (2:ℝ)*x+1=0 := by linarith
  have : 2*x+1=0 := by exact_mod_cast z
  omega

end RotorDipoleSeries

-- DipoleTranslate

namespace RotorDipoleTranslate
open OMA.S_oeis_a402155 RotorHarmonic RotorDipoleKernel Finset

def shift (a : ℤ) : Site ≃ Site where
  toFun v := (v.1 - a, v.2)
  invFun v := (v.1 + a, v.2)
  left_inv v := by simp
  right_inv v := by simp

theorem gain_add (h g : Site → ℝ) (v : Site) (r : ℕ) :
    gain (fun w => h w + g w) v r = gain h v r + gain g v r := by
  simp only [gain, ←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem gain_neg (h : Site → ℝ) (v : Site) (r : ℕ) :
    gain (fun w => -h w) v r = -gain h v r := by
  simp only [gain, ←sum_neg_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem gain_shift (a : ℤ) (h : Site → ℝ) (v : Site) (r : ℕ) :
    gain (fun w => h (shift a w)) v r = gain h (shift a v) r := by
  unfold gain
  apply sum_congr rfl
  intro d _
  have e : shift a (v + dir d) = shift a v + dir d := by
    apply Prod.ext <;> simp [shift]; ring
  change h (shift a (v+dir d))-h (shift a v)=_
  rw [e]

theorem envelope_step (j : ℤ) (v : Site) :
    envelope (j+1) v ≤ envelope j v + envelope 1 (shift j v) ∧
    envelope j v ≤ envelope (j+1) v + envelope 1 (shift j v) := by
  have e : dipole (j+1) = fun w => dipole j w + dipole 1 (shift j w) := by
    funext w
    simp [dipole,shift,show w.1-j-1=w.1-(j+1) by ring]
  have e' : dipole j = fun w => dipole (j+1) w + -(dipole 1 (shift j w)) := by
    rw [e]
    funext w
    ring
  by_cases hv : 0<v.2
  · have hv' : 0<(shift j v).2 := hv
    simp only [envelope,if_pos hv,if_pos hv',←sum_add_distrib]
    constructor
    · apply sum_le_sum
      intro r _
      calc
        _ = |gain (dipole j) v r + gain (dipole 1) (shift j v) r| := by rw [e,gain_add,gain_shift]
        _ ≤ _ := abs_add_le ..
    · apply sum_le_sum
      intro r _
      conv_lhs => rw [e',gain_add,gain_neg,gain_shift]
      simpa only [abs_neg] using abs_add_le (gain (dipole (j+1)) v r) (-gain (dipole 1) (shift j v) r)
  · have hv' : ¬0<(shift j v).2 := hv
    simp [envelope,hv,hv']

theorem summable_all (adjacent : Summable (envelope 1)) (j : ℤ) : Summable (envelope j) := by
  have trans (a : ℤ) : Summable (fun v => envelope 1 (shift a v)) :=
    adjacent.comp_injective (shift a).injective
  induction j using Int.inductionOn' (b:=0) with
  | zero =>
    have z : envelope 0 = fun _ => 0 := by funext v; simp [envelope,dipole,gain]
    rw [z]
    exact summable_zero
  | succ a _ ih =>
    exact Summable.of_nonneg_of_le (envelope_nonneg _) (fun v => (envelope_step a v).1)
      (ih.add (trans a))
  | pred a _ ih =>
    have e : a-1+1=a := by omega
    exact Summable.of_nonneg_of_le (envelope_nonneg _) (fun v => by
      simpa only [e] using (envelope_step (a-1) v).2) (ih.add (trans (a-1)))

end RotorDipoleTranslate

-- DipoleAdjacent

namespace RotorDipoleAdjacent
open Real intervalIntegral RotorHarmonic RotorDipoleBounds RotorDipoleFourier RotorDipoleKernel
open RotorDipoleIBP RotorDipoleSeries OMA.S_oeis_a402155

def Bounds (C : ℝ) : Prop := ∀ (h : Bool) (k : ℕ),
    (∫ t in (0:ℝ)..π, |filter h k t|) ≤ C / ((k:ℝ)+1)^3 ∧
    (∫ t in (0:ℝ)..π, |deriv (deriv (filter h k)) t|) ≤ C / ((k:ℝ)+1)

private noncomputable def freq (h : Bool) (x : ℤ) : ℝ := if h then (x:ℝ) else (x:ℝ)-1/2

theorem bounds_edge {C : ℝ} (bounds : Bounds C) (h : Bool) (x : ℤ) (k : ℕ) :
    |edge h x k| * ((k:ℝ)+1)^3 ≤ C ∧
    |edge h x k| * ((k:ℝ)+1) * (freq h x)^2 ≤ C := by
  let f := filter h k
  let u := fun t : ℝ => if h then cos ((x:ℝ)*t) else sin (((x:ℝ)-1/2)*t)
  have smooth : ContDiff ℝ ⊤ f := filter_smooth h k
  have smooth' : ContDiff ℝ ⊤ (deriv f) := smooth.deriv'
  have smooth'' : ContDiff ℝ ⊤ (deriv (deriv f)) := smooth'.deriv'
  have cf₂ := smooth''.continuous
  have df (t : ℝ) := (smooth.differentiable (by decide) t).hasDerivAt
  have df' (t : ℝ) := (smooth'.differentiable (by decide) t).hasDerivAt
  have cu : Continuous u := by cases h <;> dsimp [u] <;> fun_prop
  have hu : ∀ t, |u t| ≤ 1 := by
    intro t
    cases h
    · exact abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
    · exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  have norm : |edge h x k| ≤ |∫ t in (0:ℝ)..π, f t*u t| := by
    unfold edge
    rw [abs_mul, abs_of_nonneg (by positivity : 0≤1/π)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pi_pos).2 (by linarith [pi_gt_three]))
  have l := (bounds h k).1
  have r := (bounds h k).2
  have nz : 0<(k:ℝ)+1 := by positivity
  have raw := (norm.trans (integral_product_bound f u smooth.continuous cu hu)).trans l
  have oscillation : (freq h x)^2 * |∫ t in (0:ℝ)..π, f t*u t| ≤
      ∫ t in (0:ℝ)..π, |deriv (deriv f) t| := by
    cases h
    · apply sine_bound f (deriv f) (deriv (deriv f)) x df df' cf₂
      · simp [f,filter]
      · exact (filter_hd_pi ..).deriv
    · exact cosine_bound f (deriv f) (deriv (deriv f)) x df df' cf₂
        (filter_hd_zero ..).deriv (filter_hd_pi ..).deriv
  have osc := ((mul_le_mul_of_nonneg_left norm (sq_nonneg (freq h x))).trans oscillation).trans r
  constructor
  · exact (le_div_iff₀ (pow_pos nz 3)).1 raw
  · linarith only [(le_div_iff₀ nz).1 osc]

theorem weighted_edge {C : ℝ} (hc : 0≤C) (bounds : Bounds C)
    (h : Bool) (a x y : ℤ) (k : ℕ) (pos : 0<y) (low : (y:ℝ) ≤ (k:ℝ)+1)
    (freqBound : ((x:ℝ)+1/2)^2 ≤ 8*(1+(freq h a)^2)) :
    |edge h a k| ≤ 16*C*weight (x,y) := by
  obtain ⟨raw,osc⟩ := bounds_edge bounds h a k
  have yge : 1≤(y:ℝ) := by exact_mod_cast (show (1:ℤ)≤y by omega)
  have yn : 0≤(y:ℝ) := by linarith
  have ra : |edge h a k| *(y:ℝ)^3 ≤ C := by
    apply le_trans _ raw
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yn low _) (abs_nonneg _)
  have os : |edge h a k| *(y:ℝ)*(freq h a)^2 ≤ C := by
    apply le_trans _ osc
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low (abs_nonneg _)) (sq_nonneg _)
  simpa only [weight,abs_of_nonneg yn,mul_assoc] using
    pointwise (abs_nonneg _) yge hc (half_nonzero x) freqBound ra os

theorem adjacent_summable {C : ℝ} (hc : 0≤C) (bounds : Bounds C) : Summable (envelope 1) := by
  apply Summable.of_nonneg_of_le (envelope_nonneg 1) (f:=fun v => (64*C)*weight v)
    _ (weight_summable.mul_left (64*C))
  rintro ⟨x,y⟩
  by_cases pos : 0<y
  · let k := (y-1).toNat
    have ky : (y:ℝ) = (k:ℝ)+1 := by
      exact_mod_cast (show y=(k:ℤ)+1 by dsimp [k]; omega)
    have low : (y:ℝ)≤((k+1:ℕ):ℝ)+1 := by rw [ky]; push_cast; linarith
    have A := weighted_edge hc bounds false x x y k pos ky.le (by
      simp only [freq,Bool.false_eq_true,↓reduceIte]; nlinarith [sq_nonneg ((x:ℝ)-1)])
    have B := weighted_edge hc bounds true x x y (k+1) pos low (by
      simp only [freq,↓reduceIte]; nlinarith [sq_nonneg ((x:ℝ)-1/2)])
    have D := weighted_edge hc bounds true (x-1) x y (k+1) pos low (by
      simp only [freq,↓reduceIte,Int.cast_sub,Int.cast_one]; nlinarith [sq_nonneg ((x:ℝ)-3/2)])
    obtain ⟨e1,e2,e3⟩ := residuals x y pos
    change gain (dipole 1) (x,y) 1 = edge false x k at e1
    change gain (dipole 1) (x,y) 2 = edge false x k-edge true x (k+1) at e2
    change gain (dipole 1) (x,y) 3 = -edge true (x-1) (k+1) at e3
    simp only [envelope,if_pos pos,Fin.sum_univ_four]
    change |gain (dipole 1) (x,y) 0| + |gain (dipole 1) (x,y) 1| + |gain (dipole 1) (x,y) 2| + |gain (dipole 1) (x,y) 3| ≤ _
    rw [e1,e2,e3,show gain (dipole 1) (x,y) 0=0 by simp [gain],abs_zero,zero_add,abs_neg]
    linarith only [A,B,D,abs_sub (edge false x k) (edge true x (k+1))]
  · simp only [envelope,if_neg pos]
    unfold weight
    positivity

end RotorDipoleAdjacent

-- DipoleBoundsPoint
namespace RotorDipoleBounds
open Real Set

theorem lam_lower : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 π, c*t ≤ lam t := by
  have hc : Continuous (dslope lam 0) := continuousOn_univ.mp <|
    (continuousOn_dslope Filter.univ_mem).2 ⟨lam_smooth.continuous.continuousOn,(lam_hd 0).differentiableAt⟩
  have pos : ∀ t ∈ Icc 0 π, 0 < dslope lam 0 t := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | hn
    · simp [dslope_same,(lam_hd 0).deriv]
    · have ht' := lt_of_le_of_ne ht.1 hn.symm
      rw [dslope_of_ne _ hn,slope_def_field,lam_zero,sub_zero,sub_zero]
      apply div_pos _ ht'
      dsimp [lam]
      apply mul_pos (by norm_num) (arsinh_pos_iff.mpr ?_)
      exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2,pi_pos])
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pi_pos.le) hc.continuousOn
  refine ⟨_,pos t ht,fun x hx => ?_⟩
  have h := mul_le_mul_of_nonneg_right (hm hx) hx.1
  have eq := sub_smul_dslope lam 0 x
  have eqx : dslope lam 0 x * x = lam x := by simpa [smul_eq_mul,mul_comm] using eq
  simpa [eqx] using h

private lemma deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (deriv f) :=
  hf.deriv'

private lemma abs_value_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hz : f 0=0)
    {K t : ℝ} (ht : 0≤t) (h : ∀ x ∈ Icc 0 t, |deriv f x| ≤ K) : |f t|≤K*t := by
  have bd := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=t) (fun x _ => (hf x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => (Real.norm_eq_abs _).trans_le (h x (Ico_subset_Icc_self hx)))
    t (right_mem_Icc.mpr ht)
  simpa [hz] using bd

theorem filter_factors (h : Bool) : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 π,
    |amp h t| ≤ M*t^2 ∧ |deriv (amp h) t| ≤ M*t ∧
    |deriv (deriv (amp h)) t| ≤ M ∧ |deriv lam t| ≤ M ∧
    |deriv (deriv lam) t| ≤ M ∧ exp (lam t) ≤ M := by
  let S := fun t => 1 + |deriv (deriv (amp h)) t| + |deriv lam t| +
                           |deriv (deriv lam) t| + exp (lam t)
  have ha := amp_smooth h
  have ha' := deriv_smooth ha
  have hl' := deriv_smooth lam_smooth
  have hc : Continuous S := by
    dsimp [S]
    have := (deriv_smooth ha').continuous
    have := (deriv_smooth hl').continuous
    have := hl'.continuous
    have := lam_smooth.continuous
    fun_prop
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  have b {t : ℝ} (ht : t∈Icc 0 π) : S t ≤ M := hM (mem_image_of_mem _ ht)
  have ha2 {t : ℝ} (ht : t∈Icc 0 π) : |deriv (deriv (amp h)) t| ≤ M := by
    have := b ht; dsimp [S] at this
    linarith [abs_nonneg (deriv lam t),abs_nonneg (deriv (deriv lam) t),exp_pos (lam t)]
  have m1 : 1≤M := by
    have := b (left_mem_Icc.mpr pi_pos.le); dsimp [S] at this
    linarith [abs_nonneg (deriv (deriv (amp h)) 0),abs_nonneg (deriv lam 0),
      abs_nonneg (deriv (deriv lam) 0),exp_pos (lam 0)]
  have ha1 {t : ℝ} (ht : t∈Icc 0 π) : |deriv (amp h) t| ≤ M*t :=
    abs_value_le (ha'.differentiable (by decide)) (amp_hd_zero h).deriv ht.1
      (fun _ hx => ha2 ⟨hx.1,hx.2.trans ht.2⟩)
  refine ⟨M,m1,fun t ht => ⟨?_,ha1 ht,ha2 ht,?_,?_,?_⟩⟩
  · rw [pow_two,←mul_assoc]
    exact abs_value_le (ha.differentiable (by decide)) (amp_zero h) ht.1 fun x hx =>
      (ha1 ⟨hx.1,hx.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left hx.2 (by linarith))
  all_goals
    have := b ht
    dsimp [S] at this
    linarith [abs_nonneg (deriv (deriv (amp h)) t),abs_nonneg (deriv lam t),
      abs_nonneg (deriv (deriv lam) t),exp_pos (lam t)]

theorem second_filter (h : Bool) (k : ℕ) (t : ℝ) :
    deriv (deriv (filter h k)) t =
      (deriv (deriv (amp h)) t - 2*(k:ℝ)*deriv (amp h) t*deriv lam t -
       (k:ℝ)*amp h t*deriv (deriv lam) t + (k:ℝ)^2*amp h t*(deriv lam t)^2)*
       exp (-(k:ℝ)*lam t) := by
  let a := amp h
  let K := -(k:ℝ)
  have ha := (amp_smooth h).differentiable (by decide)
  have hl := lam_smooth.differentiable (by decide)
  have d1 (x : ℝ) := (ha x).hasDerivAt
  have d2 (x : ℝ) := ((deriv_smooth (amp_smooth h)).differentiable (by decide) x).hasDerivAt
  have l1 (x : ℝ) := (hl x).hasDerivAt
  have l2 (x : ℝ) := ((deriv_smooth lam_smooth).differentiable (by decide) x).hasDerivAt
  have e (x : ℝ) := ((l1 x).const_mul K).exp
  let p := fun x => deriv a x + a x*(K*deriv lam x)
  have first : deriv (filter h k) = fun x => p x*exp (K*lam x) := by
    funext x
    change deriv (a * fun t => exp (K*lam t)) x = _
    rw [((d1 x).mul (e x)).deriv]
    dsimp [a,p]; ring
  rw [first]
  have dp := (d2 t).add ((d1 t).mul ((l2 t).const_mul K))
  have dh := (dp.mul (e t)).deriv
  change deriv (p * fun x => exp (K*lam x)) t = _
  rw [show deriv (p * fun x => exp (K*lam x)) t = _ from dh]
  dsimp [p,a,K]; ring

end RotorDipoleBounds

-- DipoleBoundsEnvelope
namespace RotorDipoleBounds
open Real Set

theorem envelopes (h : Bool) : ∃ c B : ℝ, 0<c ∧ 0<B ∧ ∀ (k : ℕ) (t : ℝ), t∈Icc 0 π →
    let s := (k:ℝ)+1
    let e := exp (-(c*s)*t)
    |filter h k t|  ≤ B*(t^2*e) ∧
    |deriv (deriv (filter h k)) t|  ≤ B*(e+s*(t*e)+s^2*(t^2*e)) := by
  obtain ⟨c,hc,lc⟩ := lam_lower
  obtain ⟨M,hm,fac⟩ := filter_factors h
  let D := 2*M^3
  have m0 : 0<M := by linarith
  have d0 : 0<D := by dsimp [D]; positivity
  have m2 : M  ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) m0.le]
  have m3 : M^2  ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg M)]
  refine ⟨c,D*M,hc,mul_pos d0 m0,?_⟩
  intro k t ht
  dsimp only
  let s := (k:ℝ)+1
  let e := exp (-(c*s)*t)
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hs0 : 0 ≤ s := by linarith
  have hks : (k:ℝ) ≤ s := by dsimp [s]; linarith
  have hks2 : (k:ℝ) ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) hs0]
  have he : 0 ≤ e := (exp_pos _).le
  have hdec : exp (-(k:ℝ)*lam t)  ≤ M*e := by
    have h' := mul_le_mul_of_nonneg_left (lc t ht) hs0
    calc exp (-(k:ℝ)*lam t) = exp (lam t)*exp (-s*lam t) := by
           rw [←exp_add]; congr 1; dsimp [s]; ring
         _  ≤ M*exp (-(c*s)*t) := by
           exact mul_le_mul (fac t ht).2.2.2.2.2 (exp_le_exp.mpr (by linarith only [h'])) (exp_pos _).le m0.le
  obtain ⟨ha,ha',ha'',hl',hl'',_⟩ := fac t ht
  constructor
  · rw [filter,abs_mul,abs_of_pos (exp_pos _)]
    calc |amp h t| * exp (-(k:ℝ)*lam t)  ≤ (M*t^2)*(M*e) := by gcongr
         _  ≤ (D*M)*(t^2*e) := by
           rw [show (M*t^2)*(M*e)=(M*M)*(t^2*e) by ring]
           gcongr
           dsimp [D]; linarith
  · rw [second_filter,abs_mul,abs_of_pos (exp_pos _)]
    let u := amp h t
    let u' := deriv (amp h) t
    let u'' := deriv (deriv (amp h)) t
    let l' := deriv lam t
    let l'' := deriv (deriv lam) t
    let K := (k:ℝ)
    have t0 := ht.1
    have b1 : |2*K*u'*l'|  ≤ (2*M^2)*(s*t) := by
      simp only [abs_mul,abs_of_nonneg (show 0 ≤ K from hk),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      calc 2*K*|u'| * |l'|  ≤ 2*s*(M*t)*M := by gcongr
           _ = _ := by ring
    have b2 : |K*u*l''|  ≤ M^2*(s^2*t^2) := by
      simp only [abs_mul,abs_of_nonneg (show 0 ≤ K from hk)]
      calc K*|u| * |l''|  ≤ s^2*(M*t^2)*M := by gcongr
           _ = _ := by ring
    have b3 : |K^2*u*l'^2|  ≤ M^3*(s^2*t^2) := by
      simp only [abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ K from hk)]
      calc K^2*|u| * |l'|^2  ≤ s^2*(M*t^2)*M^2 := by gcongr
           _ = _ := by ring
    have pr : |u'' - 2*K*u'*l' - K*u*l'' + K^2*u*l'^2|  ≤ D*(1+s*t+s^2*t^2) := by
      calc |u'' - 2*K*u'*l' - K*u*l'' + K^2*u*l'^2|
              ≤ |u''| + |2*K*u'*l'| + |K*u*l''| + |K^2*u*l'^2| := by
               grw [abs_add_le,abs_sub,abs_sub]
           _  ≤ M+(2*M^2)*(s*t)+M^2*(s^2*t^2)+M^3*(s^2*t^2) := by gcongr
           _ = M+(2*M^2)*(s*t)+(M^2+M^3)*(s^2*t^2) := by ring
           _  ≤ D+D*(s*t)+D*(s^2*t^2) := by
             gcongr <;> dsimp [D] <;> linarith
           _ = _ := by ring
    calc _  ≤ (D*(1+s*t+s^2*t^2))*(M*e) := by
           exact mul_le_mul pr hdec (exp_pos _).le (by positivity)
         _ = _ := by ring
end RotorDipoleBounds

-- DipoleMoments

namespace RotorDipoleBounds
open Real Set MeasureTheory

theorem exp_integral_le {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..π, exp (-a*t)) ≤ 1/a := by
  rw [intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr ha.ne'),integral_exp]
  simp only [mul_zero, exp_zero, smul_eq_mul, inv_neg]
  rw [show -(a⁻¹) * (exp (-a * π)-1)=(1-exp (-a*π))/a by ring]
  exact div_le_div_of_nonneg_right (by linarith [exp_pos (-a*π)]) ha.le

theorem exp_moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ t in (0:ℝ)..π, t^n*exp (-a*t)) ≤ (n.factorial:ℝ)*(2/a)^(n+1) := by
  let b := a/2
  have hb : 0 < b := by dsimp [b]; positivity
  let d := (n.factorial:ℝ)*(1/b)^n
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have point {t : ℝ} (ht : 0 ≤ t) : t^n*exp (-a*t) ≤ d*exp (-b*t) := by
    have h := pow_div_factorial_le_exp (b*t) (mul_nonneg hb.le ht) n
    have hfact : (0:ℝ)<n.factorial := by positivity
    have h1 := (div_le_iff₀ hfact).mp h
    have h2 : t^n ≤ d * exp (b*t) := by
      have H := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1/b)^n by positivity)
      rw [←mul_pow, show (1/b)*(b*t)=t by field_simp] at H
      calc t^n ≤ _ := H
           _ = _ := by dsimp [d]; ring
    calc t^n*exp (-a*t) ≤ (d*exp (b*t))*exp (-a*t) :=
           mul_le_mul_of_nonneg_right h2 (exp_pos _).le
         _ = d*exp (-b*t) := by rw [mul_assoc,←exp_add]; congr 2; dsimp [b]; ring
  have hf : Continuous (fun t : ℝ => t^n*exp (-a*t)) := by fun_prop
  have hg : Continuous (fun t : ℝ => d*exp (-b*t)) := by fun_prop
  calc (∫ t in (0:ℝ)..π, t^n*exp (-a*t)) ≤ ∫ t in (0:ℝ)..π, d*exp (-b*t) :=
         intervalIntegral.integral_mono_on pi_pos.le (hf.intervalIntegrable ..)
            (hg.intervalIntegrable ..) (fun _ ht => point ht.1)
       _ = d*(∫ t in (0:ℝ)..π, exp (-b*t)) := intervalIntegral.integral_const_mul ..
       _ ≤ d*(1/b) := mul_le_mul_of_nonneg_left (exp_integral_le hb) hd
       _ = (n.factorial:ℝ)*(2/a)^(n+1) := by dsimp [d,b]; rw [pow_succ]; ring

end RotorDipoleBounds

-- DipoleBounds
namespace RotorDipoleBounds
open Real Set intervalIntegral

private theorem bound_one (h : Bool) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    (∫ t in (0:ℝ)..π, |filter h k t|) ≤ C/((k:ℝ)+1)^3 ∧
    (∫ t in (0:ℝ)..π, |deriv (deriv (filter h k)) t|) ≤ C/((k:ℝ)+1) := by
  obtain ⟨c,B,hc,hB,env⟩ := envelopes h
  let D := fun n : ℕ => (n.factorial:ℝ)*(2/c)^(n+1)
  have hD (n) : 0 < D n := by dsimp [D]; positivity
  let C := B*(D 0+D 1+D 2)
  have hC : 0 < C := by dsimp [C]; positivity [hD 0,hD 1,hD 2]
  refine ⟨C,hC,fun k => ?_⟩
  let s := (k:ℝ)+1
  have hs : 0 < s := by dsimp [s]; positivity
  let e := fun t : ℝ => exp (-(c*s)*t)
  let m := fun (n : ℕ) (t : ℝ) => t^n*e t
  have mc (n : ℕ) : Continuous (m n) := by dsimp [m,e]; fun_prop
  have bnd (n : ℕ) : (∫ t in (0:ℝ)..π, m n t) ≤ D n / s^(n+1) := by
    calc _ ≤ _ := exp_moment (mul_pos hc hs) n
         _ = _ := by dsimp [D]; rw [show 2/(c*s)=(2/c)/s by ring,div_pow]; ring
  let f := filter h k
  have hf := filter_smooth h k
  have f2 : ContDiff ℝ ⊤ (deriv (deriv f)) := (hf.deriv' (n:=⊤)).deriv'
  have a0 : (∫ t in (0:ℝ)..π, |f t|) ≤ B*(∫ t in (0:ℝ)..π, m 2 t) := by
    rw [←integral_const_mul]
    exact integral_mono_on pi_pos.le (hf.continuous.abs.intervalIntegrable ..)
      ((continuous_const.mul (mc 2)).intervalIntegrable ..) fun t ht => (env k t ht).1
  let g := fun t => m 0 t + s*m 1 t + s^2*m 2 t
  have gc : Continuous g := by dsimp [g]; apply Continuous.add; apply Continuous.add <;> fun_prop (disch := exact mc _); fun_prop (disch := exact mc _)
  have a2 : (∫ t in (0:ℝ)..π, |deriv (deriv f) t|) ≤ B*(∫ t in (0:ℝ)..π, g t) := by
    rw [←integral_const_mul]
    apply integral_mono_on pi_pos.le (f2.continuous.abs.intervalIntegrable ..) ((continuous_const.mul gc).intervalIntegrable ..)
    intro t ht
    simpa [g,m,e,s] using (env k t ht).2
  have intsum : (∫ t in (0:ℝ)..π, g t) =
     (∫ t in (0:ℝ)..π, m 0 t) + s*(∫ t in (0:ℝ)..π, m 1 t) + s^2*(∫ t in (0:ℝ)..π, m 2 t) := by
    unfold g
    have i1 : Continuous (fun t => s*m 1 t) := continuous_const.mul (mc 1)
    have i2 : Continuous (fun t => s^2*m 2 t) := continuous_const.mul (mc 2)
    have i01 : Continuous (fun t => m 0 t+s*m 1 t) := (mc 0).add i1
    rw [integral_add (i01.intervalIntegrable ..) (i2.intervalIntegrable ..),
      integral_add ((mc 0).intervalIntegrable ..) (i1.intervalIntegrable ..),
      integral_const_mul,integral_const_mul]
  constructor
  · change _ ≤ C/s^3
    calc _ ≤ _ := a0
         _ ≤ B*(D 2/s^3) := mul_le_mul_of_nonneg_left (bnd 2) hB.le
         _ ≤ C/s^3 := by rw [←mul_div_assoc]; gcongr; dsimp [C]; gcongr; linarith [hD 0,hD 1]
  · change _ ≤ C/s
    rw [intsum] at a2
    calc _ ≤ _ := a2
         _ ≤ B*(D 0/s^1+s*(D 1/s^2)+s^2*(D 2/s^3)) := by
           exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (bnd 0)
             (mul_le_mul_of_nonneg_left (bnd 1) hs.le))
             (mul_le_mul_of_nonneg_left (bnd 2) (sq_nonneg s))) hB.le
         _ = C/s := by dsimp [C]; field_simp

theorem filter_l1 : ∃ C : ℝ, 0 < C ∧ ∀ (h : Bool) (k : ℕ),
    (∫ t in (0:ℝ)..π, |filter h k t|) ≤ C/((k:ℝ)+1)^3 ∧
    (∫ t in (0:ℝ)..π, |deriv (deriv (filter h k)) t|) ≤ C/((k:ℝ)+1) := by
  obtain ⟨A,hA,ha⟩ := bound_one false
  obtain ⟨B,hB,hb⟩ := bound_one true
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left ..),?_⟩
  intro h k
  cases h
  · exact ⟨(ha k).1.trans (by gcongr; exact le_max_left ..),
           (ha k).2.trans (by gcongr; exact le_max_left ..)⟩
  · exact ⟨(hb k).1.trans (by gcongr; exact le_max_right ..),
           (hb k).2.trans (by gcongr; exact le_max_right ..)⟩

end RotorDipoleBounds

-- ScoreReduction

namespace RotorScoreReduction
open OMA.S_oeis_a402155 RotorDipoleKernel RotorDipoleTransfer

theorem adjacent : Summable (envelope 1) := by
  obtain ⟨C,hC,est⟩ := RotorDipoleBounds.filter_l1
  exact RotorDipoleAdjacent.adjacent_summable hC.le est

theorem fixed_target_difference (m : ℤ) :
    ∃ D : ℝ, ∀ N : ℕ, |RotorTwoSites.err N m - RotorTwoSites.err N 0| ≤ D :=
  ⟨_,fun N => error_difference (witness m (RotorDipoleTranslate.summable_all adjacent m)) N⟩

end RotorScoreReduction

open OMA.S_oeis_a402155

theorem RotorDual.real_response (n : ℕ) (m : ℤ) :
    |(RotorDual.marginal n m:ℝ)-2*(OMA.S_oeis_a402155.c n m:ℝ)| ≤ 1 := by
  exact_mod_cast RotorDual.all_sites n m

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R3.H2 := by
  change ∀ m : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    |2*(RotorDual.marginal n m:ℝ) - RotorDual.marginal n 0 -
      RotorDual.marginal n 1 - n*(4*OMA.S_oeis_a402155.q m - 1)| ≤ C
  intro m
  obtain ⟨B,hB⟩ := RotorScoreReduction.fixed_target_difference m
  obtain ⟨D,hD⟩ := RotorScoreReduction.fixed_target_difference 1
  refine ⟨4*B+2*D+4,fun n => ?_⟩
  have x := abs_le.mp (hB n)
  have y := abs_le.mp (hD n)
  unfold RotorTwoSites.err at x y
  have e : (n:ℝ)*(q 0+q 1) = n*(1/2:ℝ) := by rw [RotorTwoSites.pair_probability]
  have l := abs_le.mp (RotorDual.real_response n 0)
  have r := abs_le.mp (RotorDual.real_response n 1)
  have z := abs_le.mp (RotorDual.real_response n m)
  rw [abs_le]
  constructor <;> linarith
