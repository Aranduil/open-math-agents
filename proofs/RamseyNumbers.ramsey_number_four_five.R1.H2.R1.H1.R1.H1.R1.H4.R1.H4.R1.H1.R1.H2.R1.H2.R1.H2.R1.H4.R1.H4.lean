import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4
open Finset SimpleGraph
open private Key Batch Refutes cubeSat sat SatList sat_append validCl formula
  clause clause_pos clause_neg loadTree loadTree_all runSteps BitStream.mk batch_cons empty_batch
  selectK cliqueClauses positiveCo negativeCo eList wDegree mWord edgeVar baseGroups baseClauses
  symAppend permsFor span lowerClauses auxGroup aRange bRange mRange rRange leftTail
  allPairs pinnedClauses wEdge pairVars from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1 (runSteps_sound)
private def unitClause (v : Nat × Bool) : Nat × Nat :=
  if v.2 then clause [v.1] [] else clause [] [v.1]

private theorem sat_units {f : Nat → Bool} {cube : List (Nat × Bool)} (h : cubeSat f cube) :
    SatList f (cube.map unitClause) := by
  intro c hc
  obtain ⟨⟨v,b⟩, hv, rfl⟩ := List.mem_map.mp hc
  cases b with
  | false => exact clause_neg List.mem_cons_self (h _ hv)
  | true => exact clause_pos List.mem_cons_self (h _ hv)

private def unpack17Aux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, w, acc =>
    let v := w % 131072
    if v = 0 then acc
    else unpack17Aux k (w >>> 17) ((v - 1) :: acc)

private def unpack17 (ws : List Nat) : List Nat :=
  (ws.foldl (fun acc w => unpack17Aux 8 w acc) []).reverse

private def selectAt : Nat → List Nat → Nat → Option (List Nat)
  | 0, _, i => if i = 0 then some [] else none
  | _+1, [], _ => none
  | k+1, x::xs, i =>
    let cut := Nat.fast_choose xs.length k
    if i < cut then (selectAt k xs i).map (x :: ·)
    else selectAt (k+1) xs (i-cut)

private theorem selectAt_mem {k : Nat} {xs s : List Nat} {i : Nat}
    (h : selectAt k xs i = some s) : s ∈ selectK k xs := by
  induction xs generalizing k i s with
  | nil =>
    cases k with
    | zero => by_cases e : i = 0 <;> simp_all [selectAt, selectK]
    | succ k => simp [selectAt] at h
  | cons x xs ih =>
    cases k with
    | zero => by_cases e : i = 0 <;> simp_all [selectAt, selectK]
    | succ k =>
      by_cases e : i < Nat.fast_choose xs.length k
      · simp only [selectAt, if_pos e] at h
        cases he : selectAt k xs i with
        | none => simp [he] at h
        | some t =>
          have ht : s = x :: t := by simpa [he, eq_comm] using h
          subst s
          exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ih he, rfl⟩)
      · simp only [selectAt, if_neg e] at h
        exact List.mem_append_right _ (ih h)

private inductive ClauseGroup
  | raw (l : List (Nat × Nat))
  | pick (k : Nat) (xs : List Nat) (f : List Nat → Nat × Nat)

private def ClauseGroup.materialize : ClauseGroup → List (Nat × Nat)
  | .raw l => l
  | .pick k xs f => (selectK k xs).map f

private def ClauseGroup.size : ClauseGroup → Nat
  | .raw l => l.length
  | .pick k xs _ => Nat.fast_choose xs.length k

private def ClauseGroup.read (g : ClauseGroup) (i : Nat) : Option (Nat × Nat) :=
  match g with
  | .raw l => l[i]?
  | .pick k xs f => (selectAt k xs i).map f

private theorem ClauseGroup.read_mem {g : ClauseGroup} {i : Nat} {c : Nat × Nat}
    (h : g.read i = some c) : c ∈ g.materialize := by
  cases g with
  | raw l => exact List.mem_of_getElem? h
  | pick k xs f =>
    rw [ClauseGroup.read] at h
    cases hs : selectAt k xs i with
    | none => simp [hs] at h
    | some s =>
      unfold ClauseGroup.materialize
      exact List.mem_map.mpr ⟨s, selectAt_mem hs, by simpa [hs] using h⟩

private def cliqueGroup (xs : List Nat) (k : Nat) (yes : Bool) : ClauseGroup :=
  .pick k xs (fun s => if yes then clause (pairVars s) [] else clause [] (pairVars s))

private def positiveGroup (u k : Nat) (xs : List Nat) : ClauseGroup :=
  .pick k xs (fun s => clause (eList u s) [])

private def negativeGroup (u k : Nat) (xs : List Nat) : ClauseGroup :=
  .pick k xs (fun s => clause [] (eList u s))

private def graphGroups (a b : Nat) : List ClauseGroup :=
  let auxA := auxGroup 10 a 8 bRange aRange 276
  let auxB := auxGroup 17 b 7 aRange bRange auxA.2
  [cliqueGroup (List.range 24) 4 false, cliqueGroup (List.range 24) 5 true,
   cliqueGroup rRange 4 true, .raw [clause [edgeVar 0 1] []],
   .raw ((eList 0 mRange).map (fun v => clause [] [v])),
   .raw (pinnedClauses 2 8 mWord),
   .raw (((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).map
     (fun (i, j) => clause [] [edgeVar 1 i, edgeVar 1 j])),
   negativeGroup 1 4 mRange,
   .raw ((eList 0 aRange).map (fun v => clause [v] [])),
   .raw ((eList 0 bRange).map (fun v => clause [] [v])),
   .raw (pinnedClauses 10 7 a), .raw (pinnedClauses 17 7 b), negativeGroup 1 4 aRange] ++
   bRange.map (fun u => positiveGroup u 8 leftTail) ++
   aRange.flatMap (fun u => [.raw [clause (eList u leftTail) []], negativeGroup u 8 leftTail]) ++
   leftTail.map (fun v => negativeGroup v 9 rRange) ++
   mRange.flatMap (fun u =>
     let d := wDegree 8 mWord (u - 2)
     [positiveGroup u (15 - (6 - d)) rRange,
      .pick (15 - (7 - d)) rRange (fun s => clause (edgeVar 1 u :: eList u s) [])]) ++
   [.raw (lowerClauses aRange 10 a bRange), .raw (lowerClauses bRange 17 b aRange),
    .raw auxA.1, .raw auxB.1, .raw (mRange.map (fun v => clause (eList v bRange) [])),
    .raw (((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).flatMap (fun (i,j) =>
      (selectK 4 aRange ++ selectK 4 bRange).map (fun xs => clause [] (eList i xs ++ eList j xs))))]

private theorem graphGroups_materialize (a b : Nat) :
    (graphGroups a b).flatMap ClauseGroup.materialize = (baseClauses a b).1 := by
  simp only [graphGroups, baseClauses, baseGroups, List.flatten_cons, List.flatten_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_map, List.flatMap_assoc, ClauseGroup.materialize, cliqueGroup, cliqueClauses,
    positiveGroup, positiveCo, negativeGroup, negativeCo, List.append_nil, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc]

private def sparseCoreFrom (offset : Nat) (indices : List Nat) :
    List ClauseGroup → List (Nat × Nat)
  | [] => []
  | g :: gs =>
    let stop := offset + g.size
    let before := indices.takeWhile (· < stop)
    let rest := indices.dropWhile (· < stop)
    (before.filterMap (fun i => g.read (i - offset))) ++ sparseCoreFrom stop rest gs

private def sparseCore (indices : List Nat) (groups : List ClauseGroup) : List (Nat × Nat) :=
  sparseCoreFrom 0 indices groups

private theorem sparseCoreFrom_mem {c : Nat × Nat} {i : Nat} {indices : List Nat}
    {groups : List ClauseGroup} (h : c ∈ sparseCoreFrom i indices groups) :
    c ∈ groups.flatMap ClauseGroup.materialize := by
  induction groups generalizing i indices with
  | nil => simp [sparseCoreFrom] at h
  | cons g gs ih =>
    simp only [sparseCoreFrom, List.mem_append] at h
    rw [List.flatMap_cons]
    rcases h with h | h
    · obtain ⟨_, _, hr⟩ := List.mem_filterMap.mp h
      exact List.mem_append_left _ (ClauseGroup.read_mem hr)
    · exact List.mem_append_right _ (ih h)

private theorem sparseCore_mem {c : Nat × Nat} {indices : List Nat} {groups : List ClauseGroup}
    (h : c ∈ sparseCore indices groups) : c ∈ groups.flatMap ClauseGroup.materialize :=
  sparseCoreFrom_mem h

private def keyGroups (key : Key) : List ClauseGroup :=
  graphGroups key.1 key.2.1 ++
    [.raw (symAppend (permsFor key.1 key.2.1) (baseClauses key.1 key.2.1).2),
     .raw (key.2.2.map unitClause)]

private theorem keyGroups_eq (key : Key) :
    (keyGroups key).flatMap ClauseGroup.materialize =
      formula key.1 key.2.1 ++ key.2.2.map unitClause := by
  simp only [keyGroups, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    ClauseGroup.materialize, graphGroups_materialize, List.append_nil, formula, List.append_assoc]

private def replayCore (key : Key) (encoded : List Nat) : List (Nat × Nat) :=
  sparseCore (unpack17 encoded) (keyGroups key)

private theorem mem_replayCore {key : Key} {encoded : List Nat} {c : Nat × Nat}
    (h : c ∈ replayCore key encoded) : c ∈ formula key.1 key.2.1 ++ key.2.2.map unitClause := by
  rw [← keyGroups_eq]
  exact sparseCore_mem h

private structure Certificate where
  depth : Nat
  bits : Nat
  mask : Nat
  width : Nat
  steps : Nat
  fuel : Nat
  used : List Nat
  chunks : List Nat

private def check (key : Key) (c : Certificate) : Bool :=
  let core := replayCore key c.used
  core.all (fun p => decide (p.1 &&& p.2 = 0)) &&
    match loadTree c.depth core with
    | none => false
    | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel

private theorem check_sound {key : Key} {c : Certificate} (hc : check key c = true) : Refutes key := by
  intro f hf hU
  let core := replayCore key c.used
  change (core.all (fun p => decide (p.1 &&& p.2 = 0)) &&
    (match loadTree c.depth core with
      | none => false
      | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel)) = true at hc
  rw [Bool.and_eq_true] at hc
  have hcore : ∀ p ∈ core, validCl f p := by
    intro p hp
    refine ⟨of_decide_eq_true (List.all_eq_true.mp hc.1 p hp), ?_⟩
    exact sat_append hf (sat_units hU) p (mem_replayCore hp)
  have hr := hc.2
  change (match loadTree c.depth core with
    | none => false
    | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel) = true at hr
  cases hload : loadTree c.depth core with
  | none => simp [hload] at hr
  | some t =>
    rw [hload] at hr
    exact runSteps_sound c.steps t _ c.fuel (loadTree_all hcore hload) hr

private def keys : List Key := [
  (480904, 1021600, []),
  (946323, 2070176, []),
  (946323, 1047200, []),
  (946323, 1042080, []),
  (946323, 1112736, []),
  (480904, 2090144, []),
  (946323, 1046960, []),
  (480904, 1045664, []),
  (946323, 1817504, []),
  (480904, 2081952, []),
  (946323, 1309104, []),
  (946323, 63920, []),
  (946323, 1686432, []),
  (946323, 1041568, []),
  (946323, 2090144, []),
  (946323, 1029280, []),
  (480904, 1029280, []),
  (480904, 1686432, []),
  (946323, 1033376, []),
  (946323, 2081952, []),
  (480904, 2065568, [])
]
private def c_0_0 : List Nat := [
  0xc29894aeb7b6db162173222018721f17797900c8bfb9cdc7cac3be93b8c2bdbcb594b7b6c6a6d121732218727b17db00c6c4cfcdcbc3bebcb593b8b621237221,
  0xcfc6c4bf93919ab9b51e21060a4add00ac9d9692a1919b99bb944d4740dc00a3c1a892a0919a99b593101bd2404000c1c8bfbdb9cdc7cac3bebcb593b8aac6a6,
  0x9fc293919ab7b61f20711b4d07094b1b00c6c4cfcdcbc3bebcb598b8b63d3f8f3f00c19f79dc06dddedc00c3beb8c2bdbcb591b7b6cdcac759580bde00aac19f,
  0x4d07090258810092a4a095b093a9a7bb97c6b1c1a25d6d2f32d80dd2d4d68000c2bdb7c3bebcb595b8b6cdcac78081323200aabdbcb5c1a894ac9d9bbb96c6ca,
  0x3e8f817728801f2016717100bfb9be9894aeb8b5cfcdcb78772d7700b9bfc8c7cdb898bec3b294ac9d9bbb96c6ca9fc19ec2bdbcb591b7b63f903e8fda1b8033,
  0xb7b671334d0677de0a035a09048a7800c1c69fc3beb8c2bdbcb591b7b6cdcac7060759580b7700c8bfb9cdc7c3be98b8adc6caaac1a6c2bdbcb593b7b6da3f90,
  0x9ec8bfbdb9b7c3bebcb597b8b6cdcac73a038d8c3b3c00c6c4cfcdcbc3bebcb597b8b63a3c8c3a00b294ac9d9bbb96c1cfc4c6c8bfbdb591b99fca9ec29897b4,
  0xb12e2f32d400c1b1bf9795b0b9b5cfc6c4d32e327f31d300bf9897b4b9b53f89d300b0a99793a7919c9abb95c19f6d48783cded28006d7d9da8100d3d58000c6,
  0xa2c8bfbdb9b7cdcac7c6b1c3bebcb598b8b6d33a5d68653f0d90323e2f8f6500c1cfc4c6c8bfbdb595b9b1caa2c29892a5b7b62ed432310e82300f686800c1c6,
  0xcdcac797a9be93919ab8b5cb9ed1446cd7802173704a226f4905780094b5999b91a19244d2440097bba0a492a993816578715d68650093a9a0bb97b492a5a4c1,
  0xc6cab2c29694acb7b63435764900c1a692a4a095b0a7c8bdb7cdcac7bfb997a9be93919ab8b5cb9e78165c6c21d7737080224a6f4905050095b0a7c8bdb7bfb9,
  0x632600abc1a2240d44440095b093a9a7bb97052a6d2a00c8bfbdb9cdc7c3bebcb597b8c6ad95af9d9cbb96ca9ec294919bb7b63a8d3b2a8c2949563c04502a00,
  0xb0b9b5cfc6c43a8d3b8c2924327f312900c6adc2bdb7c3bebcb594b8b6cdcac7297b7c2c2900b6b7a19294c2abcaa2b995b5bdbfc8c6c4cf443225310e820f26,
  0x2a00adc19ec6c4c8bdb7bfb9cac7cfcdcbbe94919bb8b52802de0a5a4f0b2d4e290097bba0a492a993052a26295d0500c8bdb7cdcac7c3bebcb8b6c1abbf9795,
  0x93a9a7bb97c1b1abc6a294ae92a5a1b6985d6d2ed432250e602500b5b9a79395bfc4c6cfa6c1ab262adb24163221316e2a00a9a49792a0919a99bb93055d4329,
  0xbdb591b9c29897b4b7b6ca9e8e6d4806de0a035a8a04030093a7919c9abb95052a2529482500dc65052a253a3a00c1b295af919d9cbb963329563a00a4a095b0,
  0xcdcac78586383b00c19f06ddde0400b6b798bcbdc2b192a19b99bb9495af919d9cb596c19f8e3a2503682e4755060300bcb0a993a79c9abb95c19fcfc4c6c8bf,
  0xb9b7033e8f1e2021730400c298c1aac8bfbdb9b7cdcac7c3bebcb593b8b694ac919d9bbb96c6a88e3a03791e21732272044d1c3b0300c2bdb7c3bebcb596b8b6,
  0xa793b6b898bcbec3c7cd033e8f04252e480609de5a0a0300b192a19b99bb9495af919d9cb596c19f3a682e4755062e00c7cdb6b898bcbec3c1caaac8bfbdb593,
  0xb5cbb28489903e8883360600c7cacdb6b893b5bcbec3b7b9bdbfc8aac6c195bb9a9c91a777d4481e1f217372220400c4c6cfb7b991b5bdbfc89fcac195bb9a9c,
  0x83391e07095802246d1f204b0700c6cab1c295919cb7b62f3057240095af9c94ac919d9bbb96c6b1c1ab564d2f24321e00c8bfbdb9b7cdcac797b4be9896b3b8,
  0xbfbdb9b7cdcac7c3bebcb598b8b63f90063e078f0600acae94c4c8bfb9c7be9896b3b8cfcdcb9fbdbcb5c19e95b0a9a7bb97c6caaac293919ab7b6743d84903e,
  0xb5bdbfc8c6c4cf403b04371c871d125e0600c6a3c2bdb7c3bebcb596b8b6cdcac711858638040003040300b7b998b5bdbfc8c4c6cf3d0406719005651b0400c8,
  0x191b00a09a9392a1919b99b994cfa642461a1a0094aea197b492a5a4bb98c1ad626628090092a5a10396b394aeacbb986275060700b6b7a09293c2a3caa8b996,
  0x949bc392a0b8b6caa6cfcdcbc893919ab9b71a13151b0b1c642b17535f18234c1500cac7cfcdcbc894919bb9b72c2d531c00a09a9392a1919b99b894cda64145,
  0xccb5bcbec7cacd180b595b02018b0100c2bdbcb5b7c197b4adc09ed098aebbccc3b8c5b6cdcbcfc6c4ce94919bbab958028b27017a5b520c2b541800c7a1c4c6,
  0xb6a694aea5a1b79892a0919a99b893cdcac702512c196141140200ccc5bac3b8c99fcdcac7c294919bb7b65b51082c500200babbb49798d09ec0c1b891b6c3c5,
  0x9892a0919a99bb936643290200c1c8bfbdb9b795af919d9cbb96cac7c3bebcb593b8b6cdcbcfc4c6a60307052adb0916062173562215720c0a1701020100c39b,
  0xcdcac76a6914070092a5a196b394aeacbb98c1a362751006000298bbacae94b3960375050001030502020095bb9a9c91a79397a9b002266d4829020097b4a5a4,
  0xb396b0a99793a7919c9abb95c1b2756206d207086d48333cde0600cfc4c6c8bfbdb592b9a3caa2c29695afb7b613110e6b120f7e0800c3beb8c2bdbcb592b7b6,
  0x506020404000aa30205ca120b000298bba1a592ae940362020009b7b996b506bdbfc8870a000805c4c6cf37090005063b0800020301060600a1a59298acae94,
  0x3000597bba7a993b095016d010005010302040200b492a5a49895b093a9a7bb97c1a2666d0d04000402070200c608ca050ab2c20b049792a4b7b63435670500,
  0x30201c4c6cf31010002b5b9af95960609bf7d0200020132
]
private def cert0 : Certificate := ⟨8, 8, 255, 63, 97, 54, [0x857042ac214c1055082a041402096104a, 0xa2b04f9c27c613de090f84868242c10af, 0xb9405c902e3e16930b4705a2828be145b, 0xc76063a031c618280c120607c2e5a172b, 0xddc06edc35c01adc0d6b8697034ae1a53, 0xf6207b003d761d8c0ec38760c37821bbd, 0x112f8896c41342099104a88240405e202b, 0x17c98965c4b24258e12158909848442264, 0x18338beac5f522fa817d28be645f2e2f96, 0x18bd0c5dc62ec311018738c38461bc30dd, 0x1a4b0c8086330319218c30c60062fa317b, 0x1ace0d5586aaa34fa1a7a0d2a869383497, 0x1bd90dd5c6e1437041af78d7b86b42359d, 0x1d8e8ec70747839e41cef0e4407216390a, 0x1f540fa9c7bce3d9a1eca0f36479a83cd3, 0x2155903d4811e408c20021000c7d723eab, 0x22a31138489b844db21c010dfc856242ac, 0x240a1203c901c46a82351915608a944547, 0x69be34deda6f4d37969bc34ddda6ecd375, 0x69c234e0da704d38169c034dfda6fcd37d, 0x69c634e2da714d38969c434e1da70cd385, 0x69ca34e4da724d39169c834e3da71cd38d, 0x69fa34fcda7e4d3f169cc34e5da72cd395, 0x6a08b5041a81ed40e6a06b4fdda7ecd3f5, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x6a10b5081a83ed41e6a0eb5071a836d41a, 0x9b81cdc0a6e0337009b7f4dbf66df936da, 0x26e0b3704], c_0_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0 : Refutes (480904, 1021600, []) :=
  check_sound (c := cert0) (by decide +kernel)
private def c_1_0 : List Nat := [
  0x433dee7d8233389a844536065e2e2f8b0600cdd9abcaa19ea8c4c102065b0600cec9c3cfcac8c1a1c4c2d9d6d38283398200becdbaa3bfa1bbb9c7a53d317dee,
  0x2e151a7d823884393a68691e2f009fae9ea8a6c1a1e6512e00dccccdbebfbbb9a5dbd0d8d1cfc6c4d4cbc9c1a1c5d3d9babc9eaaa9c7a3d2d6b8cea4a2bdc3c2,
  0xc2a1c6c42f151a7d371e69383b851500d2d0dbd9d7d8d1cfc29fc6c41b1e761e00b0cdcca3bfbbb9c7a5d2d0d4cbc9c1c3d3dcd6d5d8c4daa19faec6c5dbd9d7,
  0xb4c7a4d2d6afcea3a2bcc3c21d1c76251817790f11881100d4cbc5cec9c8c19fc3c2dbd2d075741b1b00b0a3bfbbb9c7a5dccdccda9faec5d2d0dbd9d7d8d1cf,
  0x370600a0c1a6a79eadb1b2c0a4d5d6d3a3bfbbb9c7a5dccdccdbd9d7d8a19faec6c46c15e64d2f1d1c117d373b681800d3d9c4c69fd5dccfd1d8cdb5b0bda0b6,
  0x621800a2bcaaa9a39fad9ea7a6c1a0e62e5d4de2dee01100cccddcc5c6ae9fa1daa5c7b9bbbfa3d5d6a0c1a6a79eadb1b2c0a4066c2f15e64d1b1d11181e7d69,
  0x67172e00a1aed8a49fb1c6c4d7ba6870352500a2bcaaa9c1a39ea8a6a1bb9fb2aec6a5ccacdddee0e25de3e4e5185265070700baccb3a0b69fb1adc6a4dd301f,
  0xc4c2111a1e6971252e8538327d6f1917912500b1c5dacccddcdbd7bfbbb9c7a5d8a4d9d0bacfcac8c1a3c4d1a19faec6c2d2b0111a1e6971253b357d9a193291,
  0xc2d8a1b9c6c4dbd2d0dcd6d5d4cbc9c1a3c5c3111a1e698568387d19917f4042922e00aecccddcdac5d8dbd0babfa1bbb9c7a5d1a49fb1c6d9d2b0cfcac8c1a3,
  0x792e3b7d270100d3d6d9c2c4a3c1c8cacfc3c9ce279091412700dbd0d2d4cba3c5cec9c8c1a0c3c2d6b54026927b272700cccddad19faebfbbc7a5d9b0cfcac8,
  0xe00cdb0d9afcaa3a2bcc4c1110e1913871300a8a6da9faec6c5dcccabbc9eaaa9c1cdafa2bda0b6b4a4dbd9d7a3bfa1bbb9c7a506111a071e52692543015d0e,
  0xb9a5a2bda0b6b4c7d2d0dbd9d7d8d1cfc2a4c6c40106111a071e3037717d270e7944479a0f00ccdccdd8d1cf9fc6c4b0d2afc8a3a2bcc2c1111a0e1376170f86,
  0xb9c7a5dcd6d5dbd2d0d4cbc9c1a1c5c306010f59077d823a38840100ccdcbdb6a4a0b49ea9a7c7a2cdab111a07270e7957020700badccdccda9fb1c5a3bfa1bb,
  0xc1c9cbd4a0c7a6a79ead9fd0d2dbabcda3a8aab9baa5b1b2c0a4aebb0601666c31dd598202385084070100d2d6b3cec9c8c1a0c3c221227b07009eaaa8a3bfbb,
  0xd2d6abcec9c8c19ec3c20f44994577eb137a235003045f1900e7e91300cec9c3cfcac8c1a4c4c2d9d6d39798450f00a2bda0b6b4c1a4dddfe177e20600c3c5a1,
  0xd8d1cfc6c4bacdb39fada7a6c7a0d2d6abcea19ea8c3c2010611666c370f443399853419205003045c2100d0dbc5cbd4d3a2bdb4caa4b6c4d9b39fada7a6c7a0,
  0xd2be0f3e2300cec9c3cfcac8c1a3c4c2d9d6d39091412200dccdccdaa19faec6c5dbd9d721111a1e0106372e693b0600bbaec0b2b1a5dcccdbd0d4cbc9c1a4c5,
  0xcb9f9ea6c5c1d7ab060115e61b1d1c1e546d6e55050500a3bfa1bbb9a5b0a2bdb6b4c7a4d2b5dccdccd1a09fadc6c20111211a067d0e2217237927262d640600,
  0xccb5d1c2daa3a1b9c6c5d0b005666c010f338237853b4499460667626b710e19247e80160e00a0b6ada4c09fb2b1c1a5ccb7616a280e00dcd5d9d6d3cac4a4b1,
  0xabdccdcccec9c8c19ec3c20e05666c010f338237854499061914205a5003040c5f0400c3c1c9cbd4d5d6cddcc4bad2cfd8c7bbd7d9dbaea0b6adc0b2a5a49fb1,
  0x9fb1cac4cba4a2bdc5c1d7af01056c0f44994504e6e86e6deaeb898a120100d0dbc5cbd4c4bab1c0a4a5aeb2bbcfd1d8b0b3a1b9aaa8c6a39fada7a6c7a0d2d6,
  0x104040001050500d2d0dbd9d7d8d1cfc2a5c6c404494c9d0500d0d2dbc3c5a5c1c9cbd4c2c8ced5d6dccccd484b9b9c490400c0b2c7a5dbd2d0d4c9c3d9d6d3,
  0x820738840700c4c6a1c2cfd1d8d7d9dbd0d2c5bba50405dacccddc3781383b85110006110600cccddc1a0e1100dcd6d51d1b0e00da0504a59fb2c6c5731e0600,
  0x9ea7a6c7a0d2abe6616a290e63500f0d030e00cec9c3cfcac8c19ec4c2d9d6d35f600d0d0006071100c3c5a1c1c9cbd4d0d2dba0c7a6a79ead9fa8ae535011dd,
  0xd2d8d1cf04c2c6d6d3acd4cbc905a5c5c3b69fb1adc7a4cdd901b7caa09ea7c4c10d099d4a0b9c0363292c580300d2ab0f030300c0b2c1a5cd01b7b6b1a49fad,
  0x731e0703e6130ceb4f77dd1f0300cccddc0e1a0f070e00ccdccdacd4c9c3d9d6d301a4c0cac4cb05a5a3bfc5c1d7be0e1a030813949cebec4aed938c8d3f0f00,
  0x4a2b9d7b2a0700dccccd03abda05c5dbd0d201acd104a5a4c0c6c24302960d4409950200a1bbaeda0504a5b2c5dccd9fad9ea7a6c6a2bda0b6b4c1a4ccb30e65,
  0x9eaaa8c1d201accc03be9fb2d1c2da0405a5a3bfc6c5d0b06b657343301863079c080d59093c728e8f160c00d9d3d6d8d1cf04a5c6c4cec9c8c1a0c3c2d201b7,
  0x309c780a2b564e100800d4cbc905c5c3cdd2d8d1cf04c2a5c6acd901b7caa09ea7c4c1079c080d099d0b2c580700c0bbaedcbaa0b6b1adc7a4d4cbc9c3cda1b9,
  0x20c630708ddde292d7ce0e59c0a2b09564e3c10780100e2e3e40900dccdcc03bad4cbc905c1a5c5bdb6c6a4acd601b7b4a9a29fad9ea7a6c3a0d5af07dd292d,
  0x611010100b1c7dccd04a3bfa1bbb9d4cbc905c1a5c5acd601b7a99fad9ea7a6c3cc03bed5afa2bda0b6b4c6a4
]
private def cert1 : Certificate := ⟨8, 8, 255, 63, 69, 66, [0x8530429420ae1055082a041402096104a, 0x9f304f8c27bc121a0906842c8215e10ab, 0xa2f8516c28b214560a2a84fa827d013e7, 0xb8f85c782d2616910b4705a282d021462, 0xc71060a03048181f0c0f05cac2e501724, 0xddb86b8035b81a4a0c77863b031d018e3, 0xec1875e837881bc20de086ef437761bb8, 0x112d88268412a20901047876303b141d87, 0x12c2890ac4852242612110906444c4225f, 0x17cc8be605f2a2f9312cb896544b24258e, 0x186e8c19c60c6303318190beac5f542fa5, 0x1a4b8d2586330319218bd0c5d8621e310a, 0x1afc0d7c46b4235a01aac0d3e869f234f4, 0x1bb08dd686ea837531b850dc246e0835fa, 0x1cf18e778723c39101c850def86f6a3763, 0x1ef98f7c47bd43d9a1ecc8f34c763839e4, 0x20479022c8112401720049001080063eb7, 0x226d90e3c870c438021bf903e081ea40f4, 0x235191a888aac454d22a39151889c244dc, 0x69bbb4dd9a6ea4822240a120388d6c46a8, 0x69bfb4df9a6fad37c69bdb4de9a6f2d378, 0x69c3b4e19a70ad38469c1b4e09a702d380, 0x69c7b4e39a71ad38c69c5b4e29a712d388, 0x69cc34e5da72cd39469c9b4e49a722d390, 0x6a06b4fdda7ecd3f569fa34fcda7e4d3f1, 0x6a0ab5051a826d4126a08b5041a81ed40e, 0x6a0eb5071a836d41a6a0cb5061a82ed416, 0x9b32cd98e6cc536616a10b5081a83ed41e, 0x9b42cda126d07366d9b364d9a66ccf3666, 0x1368c9b45cda266d113687], c_1_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close1 : Refutes (946323, 2070176, []) :=
  check_sound (c := cert1) (by decide +kernel)
private def c_2_0 : List Nat := [
  0x23722300a2a8999d8d9795b790bdcbc0c2c4bbb9b192b5a4c69fbe8f8e9cb3b2cd144b401882341a0f831c105ed500beb9b3bfbab8b192b4b2c9c6c381823582,
  0xb4cbc2c0c9c6c3c4bbb9b191b5b324d66d30317ed700beb9b3bfbab8b191b4b2c9c6c37c7d31d6008e9c8d9695b18fd13a3a00c6c3cbc9c7c4bbb9b18fb5b322,
  0x741a00c2a4bd9f1a0e82d800b2b48fb1b8babf91ab9890a88d9997b792c2a2d52371544bd71676d700beb9b3bfbab8b190b4b2c9c6c375762b7600bda7ba8fa3,
  0xbb9291abb5b1cbc2c00e8278347800c2bd9e0c0bd63a00b2b3a89092bea2c6c2b795978d9d8ea4b58fb1b9bbc4c0cbb4b8babfd5237120723ad71a1cd8401617,
  0xbfbab8b18eb4b2c9c6c3676812670098a38f95969cbdcbc0c4bbb9b191b59ea88d9997b792c2c6a7be908e9db3b21a3d440b3ad6307e0d784b252660d500bd9f,
  0xbe9fc29ec6b797998da890b58eb1b9bbc4c0cb8f95969c98a3443dd5673e110c68694b100d0f790c00bda7c29e24d60c68008e9d8d9795b190d13e3e00beb9b3,
  0xbeb9b8b18fb3b2834a56525709d0583e47191b703e00cecf3e00c2c0c4b9b3bbb5c6c3cbc9c70cba8e8d95b4b1d167116942120a411a001a0c0c00b2b3ab9192,
  0xb21a0e823483100fd81c5e1000c2aebd0c9a3301413300beb9b3bfbab8b193b4b2c9c6c38788374100c490a897bab491ab98bbb5cac8c79299bc8d96b6c1c5a4,
  0xb21f1e0506481000c0c2cb9ebd93b7a3a58fac91c3c6c9b3b592b1b9bbc49f0e823483353e33106c0bd678300e00c0c2cbb592b1bdb9bbc49fc6a4be8f8e9cb3,
  0x206365985013300b5c0cbbbc4c2a68fa290a88d9997b7bda4ba94afb4beb9b8b192b3b2c9c6c3388c391e1f1070cd144b187f81351c00a6c2c69bbe8f8d96b3,
  0x95b78fbd9ebab4bb948ea1b5b1cbc9c7388c391c332e2f537c053d0b6465133500c4989691ac8fa5a3b7c69bcbc2c0beb9b88db3b2bb9493b0b5b1bd9a8c446c,
  0xc29ac69bbe918d98b3b2388c39332e2f7c3e3d5d0206553300bd9ebab4bb948ea1b5b1cbc9c70b6465133e00c0c4c3c6adab999892beb9b891b3b2c29b9c8d96,
  0xc4c6a6beb9b88fb3b2a290a88d9997b7bda4cbc2c0bb9492afb5b1388c35331e1f1070cd144b1834801800b594c0cbbbc4c3c9adb9b8b196958fa58ea09cb793,
  0x443d2e2f3e7c1000b594c0cbbbc4c6a6a09caca5a393beb9b8b18fb3b2adbda291ab9998928e9d8d9795b790c29f18388c1e1f101c5c6b702ecd1454400f0f00,
  0x8487370f009bb594b1c0cbb9bbc4c2c6adbe918d98b3b2388c1006052e2f551c00b594c0cbbbc4c3c9a3988e9c8d9695b78fc2c6adbeb9b8b191b3b20f388c39,
  0xadbeb9b3bfbab8b191b4b2c9c6c30f2d2e7c7d311000c0cbc4bbb5c29b8d91ac8fa5a3b7bd9aba94b0b4beb9b8b193b3b2c9c6c3388c39180f100506591c6c01,
  0x595b070600c3c6c9b2b48db1b8babfb3b9be9bc2bd91b79698a38f0f1018440405595a080500bdc2a6beb9b3bfbab8b18fb4b2c9c6c30f1d1e7071221800bdc2,
  0x94c2c6a7be908e9db3b21a0e0b3ad6307e0d0f732526600b000cbe948ea1b3b20506660f00c9c3c6bfba94b4bd9bbeb8b2c4bbb9b18db5b3cbc2c00539068b04,
  0x430154d630257e75260f00aca58fa39896b791cbc0c2c4bbb9b193b59ac6a9be908d97b3b26c44413602288903294f0d00bdcbc0c4bbb9b191b59e92afaaa8b7,
  0xbfbab8b18fb4b2101623711600bda2cd14100091ac8fa5a3b7930b1a0e6c0d0f0f00a98fa396bd9aab8d9998b792cbc0c2c4bb91b5beb9b8b190b3b2c6a727cd,
  0xbda96c0d271800bfb8bab4cbc2c0c4b9bbb5c6a2cac8c7bc8fa3b1cc91abb7b6c1c5a4be9290a8b3b20b1a0e0f101623716d20726e17326f7a191b740f00c2a2,
  0xb8bab1b9bba2c2c0bf9db28e9c9695b48fcbc7c9c6c30cc4908d97b5b3102371207217163f073c13613b2c08511000a2bda7cd141824190091ac8fa5a3b793,
  0xc3cc8f8d96b7b671702321491100bab8bbb9b1a2c2c00cbf97b29c8d9695b48fcbc7c9c6c3c4908e9db5b30f190b76181023117120723c17070a503b2c126210,
  0x90b5b3bd0c9ac9c6c30b0f19102a166c180d77012b090900bbb5bab4cac8cbc9c79097bc8f8d96b6b1c1a24d4c090a4e4711150900bfbab4beb9b8b1b3b2c8c5,
  0xb2cbc2c00d1d23710a200a00bd9bbab4bb8f8d96b5b1cbc9c70445460a0a00beb9b3bfbab8b194b4b2c9c6c3058a8b390d00cbc2c091ac8fa5a3b793c4bbb9b1,
  0x86030d09000cc0c2cbb3b58db1b9bbc4b2b8be595b070d00bd9bc29abeb9b3bfbab8b18db4b2c9c6c30d0402595a080400bd0c9b0d040f00bda6bfbab8b18fb4,
  0x764d2a0200098fa58ea09cb7c60c9abe9493b0b3b205060a5d04038604001a0909009a0cc6b2b3b09394beb7a3a58fac91a8aa90af920e0b097305060a0f6c04,
  0x101000394b7a0a18eb09309630400020f0300c9c3bfbab4b0a009aa8ea19db794c60c9abeb9b893b3b2bda9bb908d97b5b1cbc2c00d085a0704635f03028727,
  0x5000193b1a3a58fac91026a010004b1b5ac91930201bb7b04000102d40200060205d302000205d2060002d105000504c0c2cb3604000104410500049a0c02bd,
  0x30102d601000401c0c2cb30030001050318010001a20503bd1401000394b79da18eaa90095f030001cd
]
private def cert2 : Certificate := ⟨8, 8, 255, 63, 82, 54, [0x90d04858215e10ab08530415020a0104b, 0xa2f8516c28ac13e709f184f78243e121e, 0xc0f85ca02e4817230b8f85a4c2d1c168a, 0xd29863b031d018e30c140609c30481823, 0xdde86ee035c01adc0d6b8697034ae1a56, 0x101587b103d801ebb0ec60761c3b061bc1, 0x12c7090984844225f112d882544066202f, 0x17d58be985f4a2f9917cb8be585f262592, 0x18708c37c61bc30dd18338c18460663032, 0x18bd8c5e862f0317718bb0c440621430ef, 0x193c0c9dc64ec320218cc0c64c63243180, 0x1af70d6846aaa34fa1a7a8d270692e3496, 0x1c858e4286f6437af1bd70dc286be835ef, 0x1e698e8f474783a3b1cf20e77c73bc3910, 0x204610024800840031ef38f66879b23cd4, 0x21c010dfc856242ac2155903d4813a408f, 0x235191a888a94454722a31138489b844db, 0x69bc34ddda6ecd375240a1203c901c46a8, 0x69c034dfda6fcd37d69be34deda6f4d379, 0x69c434e1da70cd38569c234e0da704d381, 0x69c834e3da71cd38d69c634e2da714d389, 0x69cc34e5da72cd39569ca34e4da724d391, 0x6a06b4fdda7ecd3f569fa34fcda7e4d3f1, 0x6a0ab5051a826d4126a08b5041a81ed40e, 0x6a0eb5071a836d41a6a0cb5061a82ed416, 0x9b214d9026c7b363c6a10b5081a83ed41e, 0x9b324d98a6cbf365e], c_2_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close2 : Refutes (946323, 1047200, []) :=
  check_sound (c := cert2) (by decide +kernel)
private def c_3_0 : List Nat := [
  0x220a008a9a8ba79e9c52080a580a008a8b8f9a90aca686a987a29d9ba18c6052090307575c020a008b8a909a8fa5865260020200a5a3aeacaaa29d9b080a5708,
  0x8f9a90aea5a3a087a19ca29d9baca9a660520a06215c055657090a00a79c9ea9a6aeacaa9d8c71bd5b22165a5c008a9a8ba087a19ca29d9baca9a6520a056f70,
  0xa9a69291a08e89958852600a5c010858094c6a10b7480900a08d9e9d88aeacaa0b4d4c334c00a29d9baca9a65765145c00a79ea19c9baea5a366641357008a8b,
  0xab949d914746842b2f583c6e1b1f6b1f009fab999d95383c743c00a6a9aaae9c9ea797a0ac999d952f4746842b393d745800b2b44c008b8a909a8f86a79e9cac,
  0xae9c9ea7a0999295919f944746841f6a39b7672e1b1f00a6a9aaae9c9ea792af91a0ac99ab979d954746846a6d393d2e742e00a6a9aaae9c9ea7a0ac97af929f,
  0x9e91aa8dbd5b5a6b6c0e0e00909a8fa9a6a79ca8a4a1aca094aea5a3a29b8c9d9e91aa8d5fb609464784854c1f201c70bdbf2165c15bc26b6c0e2e00a6a9aaac,
  0x382a690400bdbfc15800b1b3b53c00a9a6aaa79e9ca8a4a1ac94a29d9baea5a397a099464784851f201c70210e2bb73c391f00979f99af95b72a38763c008c9d,
  0x9e88a396084b534d264400b74cc2cecd5804cbcc04008a8b909e86aca9a69c9ba8a4a19d8f87adabaaaf9a999f97929591c258b760525762031456596104447e,
  0xa18ea5a99195928d9c9ea78f9da6ac86a08a9a8ba3ae902e1f52600a021351b63c4c044401576203146126790d6a12114f0400a3aa96a29d9b26297826009b8a,
  0x142c84266a1d201c701400a6a9aaae9c9ea7a0ac99a29d9b474684393d7b2600a9a6aeaa9997a79e9c929591a5aca094a29d9b46473a2c846a1d201c70140089,
  0x9c86a08e89958852600a0902130c296a12660110480c0086a98ea18903124f12008da58e9295910c116a2900a9a6aeaa97a79e9c929591a5aca094a29d9b4647,
  0x91a79e9c8da0869b8852600a09021349116a03660b014b010086a98da188030d4e0300909a8f0414600a090c29b7b8bcba12008b8a909a8faea3a58d9291a79e,
  0x9195929c9ea7aaaea6a904120146478402036a1d201c700400a6a9aaae9c9ea7a0ac97a29d9b4746842b2f780300a5993a2602008b8a909a8faea389a58e9295,
  0xa5999295911d3a6811008a9a8b87a0940d1c05b1500d00aea3a5a79e9c87a994a18b0b1d210671071e550d00a19ca29d9baca9a66f70220b009b9da294a0aca5,
  0xa0a29d9b92aea5a395a79e9cadabaaa999af91a8a4a19f946a39b77378673a3e757c323b6d851b12008988a29d9b94a0999295910d4a11831c39b767110094,
  0xa5a3909a8fa79ea997a19c9b1183b1455e84bdbe2dc077c212009b9ca199a99ea78f9a90a5a3ae9da2919592116a1283b1453a5e84bdbec33bc0c47ac2c5c611,
  0x24236e1200a09f94af921c1b6e1d009f999e9d95adabaa387574401300a0999e9d95aeacaa397574411200a6a9ac9b9da29ca197a011122b7778311100a29dae,
  0x7c323b6d851b1c00a9a6aeacaaa79e9c3f417c130092918995886a4a0d0d00a5a3a0a79ca6a997a8a4a19e9d91aeacadabaaaf922c302b79312d8512131d6c6b,
  0x83b1452c5e840dbdbec33b3ac0c47ac2c5c6110099a0120d391cb7120092a0aea5a39d95a79e9cadabaaa999af91a8a4a19f94120d3913b967bb1cbc3a3e7475,
  0x44a180b192106711a0754040096a00198929591b725356a040004110101008f9a90600a0901290cbcb7b8ba01009b9ca199a5a99ea78f9a9097a3ae9da21112,
  0x99929591b704c20658420762815e43611615632a1b38690400c0be070001a6a9ac9b9ca19da2807f4306009698899588a0aea3a5a79e9c0193a987a18ab72535,
  0x80001a3a5ae9291899588a0879e8a06426a4a0508530500a3ae9ea7a5a90196a19c9b0642812728770700a5a3a79e9c9aa9a6019d8faeacadabaaaf9097949f,
  0x1a720a00a39ca7a69a9e9d8faeacadabaa909f94af8ca5a90193a8a4a1064281435e62611615631b5d191a720900a3ae9c9ea7a5a90198a8a4a106428136377d,
  0xaf909f8e0407050809c7c8cac90a10630f0900a3ae9c9ea7949f99af92a5a90198a8a4a10642811b380a6e36377d0a00a3ae9c9ea7a5a90193a8a4a106428119,
  0x9e9d8faeacadabaaaf909f99929591a5019304064281430705bdb067626116156338086a190b0500a3ae9ea7a5a90198a19c9b0407064281053637097a0500a0,
  0x96adabaaa8a4a1af929f98050467066a07796c2831786b2723826e340600a5a3aeacaaa29d9b3033780700aea5a3a79e9caca9a60b21710e220600a3a79ca9a6,
  0x6d82170100a091a79caca9a6a29ba50196a8a4a193af929f989e9d95adabaa050406186a07792831782782176e34757440060095a79c9eaca9a6a29b9d91a501,
  0x5010414050005010402020004011f05000111040092a0a29b9da5a395a79e9caeacadabaaa90198af91a8a4a19f93040506356713187b74363e757c333237,
  0x203010d01000501040303
]
private def cert3 : Certificate := ⟨8, 8, 255, 63, 85, 50, [0x1356098304c1026031301097544ba225cc, 0x139809cbc4e2c2715138889c304d6a26b0, 0x13f889fc04f22279013c609e204e722735, 0x14090a044501e280b14030a0144ff427f6, 0x14390a1b850d82869141b0a0d45062282d, 0x14528a2285112288714418a1f850fa2873, 0x14688a318518428bd145e0a2b8515a28a9, 0x14808a3f451f228de146e8a36c51ae28d2, 0x68030a57452b02954149c8a4d452622902, 0x682ab4119a044d01f680f34071a018d007, 0x68463421da10cd07768313417da0b6d056, 0x689bb44c9a262d0df6868b4339a19ad097, 0x68c43461da2d0d16368b134585a276d13a, 0x69043481da3aad1b168d03467da31ad18c, 0x6940349fda49ad23c691db48e5a430d20d, 0x698634c2da614d2e4696cb4b51a5a6d285, 0x69fd34fe5a7f0d33f699a34cbda638d311, 0x6a0135005a800d3ff69ff34ff5a7f8d3fb, 0x6a0535025a810d4076a0335015a808d403, 0x6a0935045a820d40f6a0735035a818d40b, 0x6a0d35065a830d4176a0b35055a828d413, 0x986835085a840d41f6a0f35075a838d41b, 0x9b81cdc0a6dcd36e59b724db8a6dc336e0, 0x9ba54dd226e8f37469b844dc1e6e0d3704, 0x9bc74de2e6ee337709bb64dda66e99374b, 0x26f6b37b39bd84deb66f273792], c_3_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close3 : Refutes (946323, 1042080, []) :=
  check_sound (c := cert3) (by decide +kernel)
private def c_4_0 : List Nat := [
  0xd7d3ceccc5a3c8d1b6a6c3a4bebccae0d9badfd8c9dad6d2c6a8cbc7ded5d4247ce117e8812221a09e3f7c00d9b6dfd8c9dad6d2c6a4cbc7ded5d4198a882ee8,
  0xc3a4bebcd1b8d0a6bfcaded4d5dfdad8a8cbc9d2cdccc5a5c7c6d9c1e1e2e31722821be48b9f3f31a08f323200dad2c7ddd6d3c6a8cbc8dcd9d79e9f409f00dc,
  0xd4d5d8cfcdc5a5c9dad6d2c6a4cbc7d9bb8b34279188288800d2cdc7d3ceccc5a5c8c6dcd9d78f90358b00dad2c7ddd6d3c6a4cbc8dcd9d788892f8900b6e0ba,
  0xdedcdbd8a3a1aac9c748141647630a254f1f00b6b8a6c3a4bebccbd1bad0a8c4cac5bbd5bda5c0a3b9b7c6a7e11789e2e388e4e51be6821fe798272b741b00de,
  0xe1173281892e1b8a572f1f6c2b2c7a1b00c7c9b0a2a3d8dbdcded7d9d4d5c6c8aaa1d3a4a9abb11f090b41474e141525641f00d5d4b1aba9a4d3a2b0c8c6d9d7,
  0x1ae81a00d1a6c3a4bebccaa8d5b61be117328189181f00c6c7b9a3a7d2bdd9d5a8cab4b5a2c4d7dca6acada1bfa5c9cba4d8dadfd4debcbec3b6d1c5cccd7c7b,
  0xdb0850510b1f00dad2c7ddd6d3c6a3cbc8dcd9d77e7f241b00c7cba8c6d2d6dabad9e0d5cabcbea4c3a6c9a3c5cdcfd8d4de1b231f7d1a812022219e1a00e0b6,
  0xcbc8dedcdb2a7978362500d4dec9cba3d8dadfd7dcbabca1adabcaa6d9d5b6d2a8a4bec7c61a1b23802420219f1f521918862100e0afddc8dfa3a1aacbc9dedc,
  0x49145546c0d30146a0400b2aaa9a3b9b0d5d4deaed3a1abc8c6a7c4b5b4caa8dbbbdcd9d7d8a4a2b1c9c7420f43600904546c29156a2900e0bbdfc9dda5a3b7,
  0xa2b5b4caa8695f14036c0d00ccd2b0dfcbacaac0a3b9b7d1bbaecfcdc5a5a9d3a1abc8c6a7c4b5b4caa8d7b2dcdbded5d4d8a4a2b1c9c787424b29794c762609,
  0x300aedca7c8b7b9a3c0a5a8cab4b5a2c4b2dbd7d9dec9a9aaa1b0acc7aba4d8b1040a0b46554c43300d150f6c75030300d3a4b1c6a3b9b0c8ded5d4dcaea7c4,
  0xb0c7c6033a1c1b1e973b1d7be1178285842230671112620400a6caacada1bfa5b6d5d9a8bcbea4c3d7dcc9cba3c7d8dadfd4de1a1b238024218119e818255703,
  0x238024136616650f00dad2c7ddd6d3c6a6cbc8dcd9d7040395963b0d00d4dad8d7b8cdccc5d1b6c3dfc9dda6bccbc8e0badedcdba4beb5b1caa8d5d9b3d2a3a2,
  0x6749201f9f0400d4dec9cba3e0d8dadfb8d9d5b6d2a6a4bcc7c6030d1e1b23801d041918830400d4d5c7b8d8dad7d9e0b3dfc9dedcdbdda3a2b0cbc8030d1e1b,
  0x9b9c3d0a00ddd3c8dad6d2c6a1cbc7dcd9d75d5c0a0400030d040300b8e01e040400bad5a4caa9aba1b1a2a8b5bed7d9dcc9cba3c7d8dadfd4de1b2380240f04,
  0x8d8e360d00dfd8c9dad6d2c6a6cbc7ded5d497953a0700aed4dec9cba1d8dadfd5d9afd2a8a7c4c7c604095e02010607990600dad2c7ddd6d3c6a7cbc8dcd9d7,
  0x379b055a5b0b0700d7dcc8a6d3ddd4deb3dad6cb03a5c0a3b9b7cad9d5c2d2a7a2b4c7c6073b963a1211710d7738376d0d00e0b2ddc8dfa6a5bfcbc9dedcdb10,
  0xded5d40409010a060b812d89562e0600e0c207390b00dbdcdec9cbada1a6dfc8ddaee0c7a7c6d2d6dac2d5d9cab0b4a2b9a303a9aad4d3d7073b963a0d446138,
  0x58340400ddd3c8dad6d2c6a5cbc7dcd9d79392350f00dfa2a1a9cbc90b4a0d00dcdbded5d4ddd6d3c6a2cbc81614720b00aea6c3bebccaa8e0bddfa4a1abcbc9,
  0xdee0062a0f0c3427940e28680600bbded5d4e0b2dfa4a2b1cbc989272e0f100b6b0600d4d5dec9cbaca1a5dfb2e0a7cab0b4a2b9a303b7c004090677610d100f,
  0xb7c0a7cab0b4b9a303e0dfdad8c9dcd7d9ddd6d3a2cbc8b2d5b3d2a6a5bfc7c6617707130b7312150e720c118c0900c6c7b1a2a4d2bbd9b2c9cba5d8dadfd5d4,
  0x810c08109f0f310c00e0c1d5d4dad8c7dfc9d9d7dedcdbdda8a2b5cbc80c339f3fa07040166f0c00ded4d5dfd8a5c9dad6d2c6a2cbc7d9b20f340c94710e0c00,
  0x530e00e0afdfa8a7c4cbc9ded5d4089f9a3f0800d5d4dedcdbddd6d3c6a7cbc83c3e9c0d00a5c0b703a3b9a2b4b0a7a6c3a4bebccaa8afe0b2d5c10477610609,
  0xc6c7ada1a6d2c2d9d5a8cabcbea4c3aec9cba7d8dadfe0050d0a9d0801020e813738590100c9cba7e0d8dadfaed5d9bdd2a4a1abc7c60c04050d9d020a012b2c,
  0x4020b020003b30201e01304000107030003a6caabada1bca401520100020306030001a5caaaaca1b7a3034d030001a3caa9aaa1b0a203440200040c010100,
  0x203c9cbb4a2a70401df6e010001050d030005c20301e0390100010905
]
private def cert4 : Certificate := ⟨8, 8, 255, 63, 65, 61, [0x85a842b82154105a082c0415820a6104f, 0x9f684fa027cc13e409f10487824321215, 0xb9185c7c2d24168d0b448519428bc145a, 0xc738638c305c18270c118607c2e5c1727, 0xd6f86b6c35ae1a5b0d2b0694831e418eb, 0xec5876183b041bc70de006ef035cc1ae1, 0x104c082504066202e101507b283d861ebf, 0x12c8896344854242512108897844b4209f, 0x17d48bea05f4e2fa617cc0be5c5f2c2f94, 0x18760c39c61c4306618328c19060862faa, 0x19078c65c630e318018bd8c5e8621e30ee, 0x1a7c0d3dc696634ab1a540ca1c650a327a, 0x1af70d6806ac435601aad8d5586aaa34f9, 0x1bdf8def46ec837571b848d7ec6be835ef, 0x1d250e78c73c439e11cef8e49c723e391c, 0x1e780f3a079ca3cd91e6a0f34c76403a4c, 0x200a9000c7d563df41ef90f79c7b343d99, 0x215610aac8138409a20479023480404018, 0x22a4113e089e044ed216410b00857a42b1, 0x24159208c904046bf235b91ad08aae454a, 0x69be34deda6f4d37969bc34ddda6ecd375, 0x69c234e0da704d38169c034dfda6fcd37d, 0x69c634e2da714d38969c434e1da70cd385, 0x69ca34e4da724d39169c834e3da71cd38d, 0x69fa34fcda7e4d3f169cc34e5da72cd395, 0x6a08b5041a81ed40e6a06b4fdda7ecd3f5, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x6a10b5081a83ed41e6a0eb5071a836d41a, 0x4db626dad36d39b694db426d9b36cc], c_4_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close4 : Refutes (946323, 1112736, []) :=
  check_sound (c := cert4) (by decide +kernel)
private def c_5_0 : List Nat := [
  0x77ba9d0f578bb9f2f6798f548a72910000ea75bddf4fb7e3e1f2ec76940a654530f400f87e3cdecee78bd5f2e020105363d1e0f000fb783c9e8eb74bbdd4e876b807e3c4ca90763c,
  0x26aa154561e001e6f97b3b5eaf1773bdd4e879398ae3d2013c9aa7549387800783c9f6ea75bddd0ef703b478401da61343f1d801e6f67cba9d6f774bd1e0f27d900a2a5531488000,
  0x76960b65c570f0003b1e0ec00e172b7ddaf97b3cdeaf1773bdd4e8793907a401e25c903f251314ea1248f000f475bb9d2e87dbc9e0a25012c7e0076b99dce87a3add2fb793c0803c,
  0x1e001e0f27dba1d2ee75bd1c6ed753bde6f67c910b43d561093c9c230f400f37b3e5f6f2783ddd6ea2d1647aae1e801daf27b38ddce97410886444e0f400ea75bddf4fb7e3e1f2ec,
  0x7544870001c3a9d7111c00070e9744407000743a61e38003a9d6f77d3edf8f87cbb1da351c0e52a35003d5e2fb793c1e8eb76b8ddce977ba9d0f97b3cc783d5790cb2ad212713a47,
  0x743d1d6e97dbc9e0a8551587a00783c9f6e975bd1d0ee79bd9f23923a713c461c801dee87bbadd4fb793c13a9f230e400f97b3cc6a371c0dc00f578bb870961c00071131c00070eb,
  0x70b95be39228f1263548244650b860fa1a3a4bc386634003c1e4fb753adeee877bcdecf91f93142a3258cc00f67e3b1daf578bb9deea743c9b8351b8e0683d2a8c95694198c800ee,
  0x1b42c6e0077ba1eeeb750ddf6f2780d128951b0d800341b8dc00346cb89b63b490d000dd73b6c76ef743ddd6ea7dbc9e03c498dc68944a8d86800710edb6e76eb61bcd97e3b5d8e0,
  0xe82400f0793eda6d658349dcf17ab55a2e975bd1e6f67c8281609351b01008003ddd6d577ba9d0d158351a4fb793c0d6690402c00fb7d3f1f2f87bbadd4d158355a80b051ac1400,
  0x7b3cce6740c86800c576ac9aeb85cac17eb159ae980612f025fa1a05801e0f27db49a8b268ba1d4ef6abadeef37b3e4121e3e9ec3a09003b9d0d27a3add2d159355a6fb793c0f47c,
  0x76bb1f6f0793d5e2ee692c5acf475ba5a2b56ab4decc2379fc2e28091d50a1309001e6f67cb49a8b168ba1d4ef69ba5dcf0793ec3418389c83218003d1d2d37bbadd4d158b55a8f9,
  0x600f86a170a8591c1900351aab368ba9d6f77d3edf8f87cbb1da231209500130033d66cb6535d6eee74b4ddeea743456ad4693e5ecf33f84906841484800c46033d66cb6535d6efc,
  0x6844c4197e86800b1623016acf59b2d94d75bbb5846f3f8442200613b582b4662c178bb6bad4220d3383400b3652c178ba68ad4100b32848321a003b426211106432007e3b1dad8,
  0x743456ed4693e5ecf30e8785a8b440b83c007a3a5a6f775ba9a2b76ab51f2f679a25142e0f001a8d55bb45d4eb7bbe9f6fc7c3e5d8ed160bc608a0e80164c6582ed72d15a020161a,
  0xc82c0a0603a3424000884822005f3f1d8ed6c311fc3e1a8743c2a1581016170a8591e04003f1d8ed6c3107c350402c301a0b8542c1d0f0a8568f04001f6f2783d5e2ee6b34ddeea,
  0x58b199ab47bad560bc7d31df2bd75ac990d577ba9d0d15b351a4f0671da026d0c024ca1f3202826600618ccc7743210d01c011e50e270c80200ff0c001f8ed76361743e1a84c4222,
  0x652f174b5763058cbb6b2d184f863ba96cc868ac57eb05cae1a8b27caf4ed0136860ca090987cc87705180cc0c31864281b3c1740402002e180c17635992ba652cddad75caed7ec3,
  0x7e3b596c45bac580b05d2e1acb3762f9fc0408849fa133f008020b0b9b8c003008017ab6682c588c36baddf8ec76b6170fe1f0d402050301ce0170a85918010030ddac966b5d80b3,
  0x743a9ded374bb982f20283902821301400c0582e970b37abc562d679325ecc1773a5d0d15a34da50a2f9d4400f4081400b1602e166ca582f174d65abb184603304004005ab3d94d1,
  0x1b8d06c01008017cec5bb5980c458b2d66b668b1990b266ad1dafc6bae576b0043fa040400846061309009fa0704c10160d324142e763700e0d07844240a01003cdecf96935168d1,
  0x200b686836768c40200008cc040000b7dcae10125c02001a0c80400
]
private def cert5 : Certificate := ⟨9, 9, 511, 63, 73, 63, [0x90b04834226c10f408530429420ae104b, 0xa2a84f9c27c613de09ee848842440121a, 0xb4505a042b5415680a308517c28b61456, 0xd6e06b5c34ae1a530c16060a82e3e168e, 0x112d8824c405e1d8e0ec6875e839461c61, 0x12cc896604b24258e12c2892b848d8225f, 0x135b09ac04d5826a3133c899d44ce02630, 0x13c609e204efe273c139a89cc04e5e26b7, 0x14268a0c4505a282414078a02c500c2792, 0x14780a318518428bd14548a29450ac2852, 0x14a58a4d45262292814820a40c51fa28f9, 0x17d50be985f322f9614af8a57852b02954, 0x193b0c660621e310a18338c19860c22fab, 0x1b850d6846b4034f41a538d27c69383497, 0x1d8e0e79073bc391b1c898e4407216390a, 0x20060f6687b283cdc1e6c8f35079a63b1d, 0x240791a8c89c844e1226e1136c855842ab, 0x67ca236c10b4a72b835df9207c902e4814, 0x68b1b43c1a12ed08f6843b40fd9fbecfde, 0x693fb4841a41ad2086903b45cda2d6d168, 0x6985b4b91a5b8d2d9696a34a21a50ad280, 0x69bab4cfda66ed3346997b4c71a622d30c, 0x69beb4df1a6f6d37a69bcb4de1a6eed376, 0x69c2b4e11a706d38269c0b4e01a6fed37e, 0x69c6b4e31a716d38a69c4b4e21a70ed386, 0x69cc34e5da72cd39469c9b4e49a720d38f, 0x69fc34fdda7ecd3f569fa34fcda7e4d3f1, 0x6a0034ffda7fcd3fd69fe34feda7f4d3f9, 0x6a06b502da814d4086a03b5019a808d401, 0x6a0ab5051a826d4126a08b5041a81ed40e, 0x6a0eb5071a836d41a6a0cb5061a82ed416, 0x9b63cdb126d8736a16a10b5081a83ed41e, 0x9b7c4dbd66de736f09b76cdba66dcd36c9, 0x9b974dcae6e1b370b9b844dc1e6dfb36fc, 0x4dcd66e693731], c_5_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close5 : Refutes (480904, 2090144, []) :=
  check_sound (c := cert5) (by decide +kernel)
private def c_6_0 : List Nat := [
  0xc3a400718c8ac27100718b89c17100718a8cc07100898bbf710078837749a949008983a4a671a96c6c00998f9b9290978c8b3c3d717100a5a6a8a600a4a5a7a5,
  0x20200807f8f90768e83a963ab49ada4a605063e6dae3e009b9499969397803f3e693e00a6caa600a68c8ac9a600a68b89c8a600a68a8bc7a600898cc6a60071,
  0x336e31324f330091988f92999b969a95949c77a40c0b34334f3300928d876c3a39029ea0a3a23f0079887a0252a43f020071c43f007a797e887d8f75525da4c5,
  0x2f304f070097808f93768e7f33a4525d6905076705009094768e7fa6520608675d0049bc5200498a89bb4900898aba4900918f92978398959996939c77a40c0b,
  0x53a3b580b0049bd0700aeafb006009891978399928f9c77a40b0c05076e062e4f050080978390947698918f8e7f33a652656e06082d6706009a919b92909c77,
  0x909b8f92997883777e887d8d967c3c3d056c074a0b2f5e1416330b008e8a8961be3300909b8f999296868e793c3d053738562f00909b8f999296878e7a3c3d,
  0x893d654b3c056c4e1110084c64163738357216007a889c799287918654573a360216007883909799928f9b969a95949c773e3c3d6eb14baa2eac060b11104f06,
  0x56c4f10096836543a39255874480900928d869b81978c8b6c37352f227336009996938d868e8a894435722f008f99909b9a959476787780837f92968d868e8a,
  0x61632091107035e37352f56734503008d7c9b75978c8b937b6c140333621203008f788380907795949a769c7f8879928d879b828e7a978c8b9996933d654b3c,
  0x887980837f928d96868e8a893e3f3c3d056c4b656e03312d4e11085464373538720300777883908f99937e887d928d868e79978c8b9b96943e3c3d6e4b3f056c,
  0x3c3d3f0305545e141506610b131c6203009b949996939778110f500600928d868e8a89978c8b9b96946c37352f727345050090997897959398918f779b94767a,
  0x62050099939b9694978c8b1c1e6205008d877e887d03a56c05399e5c9db8b6b703008d87b93905008f9b907a797e887d8d927c8e8a89947b999693978c8b6c3e,
  0x3543417306008f92997d887e797a545e0501a40c01007a797e887d8d758e8a8999939b9694978c8b545e015a0f115b01008b8c9790929b8f99898a8e0561181a,
  0x9e9fa107008e8a899b969472074506006c030106030094969b898a8e868d350672074506008e8a89978c8b9996937273440700868d9b9099928f978c8b6c0301,
  0x939c7a52a40e0f590c009c7e0905600b008b8c978f9198909a898a8e0961191762090098939a9594978c8b1b1d6209009b9099928f978c8b02a3074341730800,
  0x460bb2b3b40c0e10b5290b008e8a89908599928f978c8b0f6f2c2e70100099939b9694978c8b3234700f00787780837f818d7689794d661f04550e0098959996,
  0xa566b21266a0800898a8e9396998f928b8c97819b8d7f8380030c661f226b26276a0c008d9b848e8a89978c8b99928f290f2a6f702e0c00919a90929b8d8447,
  0x6080b0600848d290a0b008b8c9790929b8f99898a8e0f6f2e30700a00887a78770380837f90948d9b7679978c8b968199928f8e8a89080b060c534d660d111f,
  0x246a27286b02009a9098918f978c8b02a307424073020006010100060806008b8c9794969b9399898a8e818d927f8380038f904341730b66201f6a27286b0800,
  0x25c0100019e0200038502018d2b0100020a030078770380837f01828d767a88794d660223049e5102009c067d9201828e8a8999939b9694978c8bb209055f02,
  0x5020104b401000203b502000104b3050001b20400017d887e
]
private def cert6 : Certificate := ⟨8, 8, 255, 63, 90, 47, [0x1305098244c0c26051301897684b9c25cc, 0x135889ac04d5e26ac135509aa44c222610, 0x13c309e144e722735139809c4c4e2426b2, 0x13fb09fc44f1c278d13c609e2c4f102787, 0x14198a0c45056281414058a0184ffe27fa, 0x14528a290514628a214408a1f850ee2869, 0x14630a308518228bd14558a2a8515228a8, 0x14970a3fc51fa28f9147b8a36c51ae28d2, 0x14ac0a55052a62937149a8a4c45260292f, 0x6827b40c1a044d00c6805b4029a010d007, 0x683bb41c1a0c4d05c682db4165a0acd055, 0x68b0b4531a26ed1326898b423da10cd085, 0x68d8b468da31ad18b68c4b4621a2d6d162, 0x6944349fda490d23f691cb4841a40ed1d0, 0x69fdb4fe9a7f2d3f8699bb4c51a616d2dc, 0x6a023500da804d4016a0034ffda7fad3fc, 0x6a063502da814d4096a043501da80cd405, 0x6a0ab5051a826d4126a083503da81cd40d, 0x6a0eb5071a836d41a6a0cb5061a82ed416, 0x9b3e4d9ee6cf530df6a10b5081a83ed41e, 0x9b50cda826d3d369d9b4e4da026cff367e, 0x9b564daa66d5136a79b534da926d4736a2, 0x9b854dc1a6e0736e69b724db866dc136ae, 0x9be9cdf426f2737929bc84de3e6f19370b, 0x9c0d4e05e702937dd9bedcdf6a6fb337d6, 0x2703d381d], c_6_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close6 : Refutes (946323, 1046960, []) :=
  check_sound (c := cert6) (by decide +kernel)
private def c_7_0 : List Nat := [
  0x2d615f2bb40099908a938e8d86698887a09795605e2bb4009597a0878964868d8f948a909c989b9eb41c49471b1b0099908a938e8d86648887a0979548461bb4,
  0x82b4222150009597a0878966868d8f948a909c989b9e5023514f22220099908a938e8d86668887a09795504e2250009597a0878969868d8f948a909c989b9eb4,
  0x8e930238390b0200a09795936968858799908e86628a889b6f0209583a040200938e88948f8d866289879e9b9838390bb500709205b4b400927bb41b18510092,
  0x9e9b982756572827006478626d6b8c66505104330400688c787a648166a0979599908e86628a889b70505144b4b50609023a080400989b9e878962868d8f9488,
  0x6d676681647a788c68926f2735223744015400a2505100a5a35000a7a8a92800989b9e878967868d8f94888e93275455282700a09795998e889c908f86678a89,
  0x1d4448006984998e889c908f86678a899879525657491916160099908a938e8d86648887957b48461919009c908a948f8d86648987957b49471949008680626e,
  0x68858c9f74917e657f6376728b694c2048191c405359111f3e1100998e889c908f86698a899d9a9860612c1c009e9b9849191c19007e927c6681647a788c6820,
  0x908f868a899e9b98657f7d6784927e9f83a16968858c8b1c60612d4c532026591c00989b9e898a69868f909c888e999597a0112b60612d11007d92758a6784a1,
  0x4859141f4d1900938e88948f8d86648987987b46471a160069867d7f658467aa28511b544a2716111100698c7d7f6584679597a0111c2b194c481100998e889c,
  0x87272c2d164c201959141f4d14007781647a788c68977c938e88948f8d866689879e9b98a9a8501614441e4e4f23140092a168858c9777917e9669657f8b8720,
  0x826784657f7d8c692248214c160051a4a614006784657f7d938e88948f8d866989874aaa2851115e5f1411009d9a9e9b9867847d92a168858c917e9669657f8b,
  0x112754a71416480537444c01020638390b02006784657f7d8c6905484c05008266806e6d8c67929b7099908a938e8d86628887a09795213705083a3809050092,
  0x688887a097955c5a29050077927b6784657f7d8c692711021ba213184c0200806e6d6681647a78686784657f7d8c69926f9770938e88948f8d866289879e9b98,
  0x80626e6d6681647a786892776784657f7d8c69020527a250a735223744134cb406009597a0878968868d8f948a909c989b9e052a5d5b29050099908a938e8d86,
  0x6b6a8c640525374c2220a2301b0c2f08001ba2060600698c7d7f658467047902927713154c060086668178647a6375718c6892730205063c431b443d0c020086,
  0xa2ab2e0e00657f7da167848b917e83688576758c6992746371626b6a8664244b531f25a2420fab2e0f00028366806e6d0467847f7d697e726c86659273637162,
  0x699e9b98084244220cacaf2e30b0adb1aeb20eb3174534070a03323f12020064866a6b62716374917e928b8c846769a17d7f6583856875760f4159254c53200e,
  0x866a6c72638e0668787a648175768508424402220c31300d1d364c100200668178927371726c650402917b7aa1646b8c8b709d9a6f8f626a8986688563767588,
  0xb50903030002989b9e898a62868f909c888e993a3b0b0300786d666371626b6a8c6406927302332fab220c0200749b698c7d7f65846704886d6e6280667c9273,
  0x205730301920c010001698c75766385680442010003ab03000222050001688c787a648166064402009203026f01050100a0979502
]
private def cert7 : Certificate := ⟨8, 8, 255, 63, 62, 63, [0x857842b8215610a6082a0414c20a0104b, 0xa2f8515828aa13e709ef0486824321216, 0xc7186388304a181f0b9205c7c2d1c1463, 0xddc06edc35b81ad70d2b8694c31d218e6, 0x112f8896c413a20901047880bc40561ebb, 0x17d28be645f26259212c889638484c2422, 0x1a4b0c6606328319218778c19c60643031, 0x1b840dc186b4034fa1a7a0d27c69383497, 0x1e6c8f35079a63b2e1cf20e7786e143709, 0x215890ab085563eae1ecd0f6647b283cdc, 0x22a51139089c244dc226d90e44870042b4, 0x240a1203c901c46ab235411a8c8d444558, 0x69bdb4de9a6f2d37869bbb4dd9a6ea4817, 0x69c1b4e09a702d38069bfb4df9a6fad37c, 0x69c5b4e29a712d38869c3b4e19a70ad384, 0x69c9b4e49a722d39069c7b4e39a71ad38c, 0x69f9b4fc9a7e2d39869cbb4e59a72ad394, 0x6a083503da81cd40d69fbb4fd9a7ead3f4, 0x6a0c3505da82cd4156a0a3504da824d411, 0x6a103507da83cd41d6a0e3506da834d419, 0x9b594dac26d5f36ae9b564daae6d54d421, 0x9b79cdbc26da536d19b674db326d6d36b5, 0x4dbea6df136f5], c_7_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close7 : Refutes (480904, 1045664, []) :=
  check_sound (c := cert7) (by decide +kernel)
private def c_8_0 : List Nat := [
  0x96007e768c818d83828b7d7c8e259798999a9b2d2e5eaa00797392579b9b00a860a9007f7a798d828c83818b7d7c6031306160008c858d87868b7d7c343561a8,
  0x7370717e8c818d83828b7d7ca996ab5310151656ac00747e1a24ab00797a7f85878c81837c7d8b245c21235b240083828d87867f7a7922245b2400767e25aa96,
  0x6d4fa742008a69686e788c858d878689648b6d5f424d3435024fa73500a99696006f737096ab53ac96007c7d8b86878d858c797a7f717e10ac54181956ac006f,
  0x8d6c7a7d7386753a38353233424d61470250093d25270a9258592002007e87748d6b7f7a798b7d7c8c83811a1c095b5c21090069686e786d8d64444e034d008b,
  0x12109c4a1e007e87767a7f67867582777d73252792583f2029590a007e87747f6682758c83818b7d7c1a1c3e1e215c09007c8b8485886989648a6e67667e8776,
  0x848b7d7c8d8382697868383a353233618e8f9002061e409102007c7d8b858883828d648a6e89868470736f877e717a6a3a38353233424d61080603500d090a53,
  0x697868914035001ea629001e8988a41e001e8889a31e001e8685a21e001e8586a11e001e8281a01e001e81829f1e001e7d7c9e1e007c7d9d1e008788858986,
  0x828370736f8d657e717d6a038e8f90063508090a5305109c4c090082838d648a6e70736f898684877e717a6a8e8f90063508383a4d03090a50530d12109c4a03,
  0x7e87767a738685758b7d7c25279258201f5c090087868d83827f7a796e786d7e648b7d7c3a08064803094e010a52030087858c83817f7a790e0b510a008687,
  0x88858986848b7d7c383a02a85f32336102008a89846978687e877467667f7a798685778c818d83828b730229383a034447340743093d1a1c3c5b2b2a21225a02,
  0x545556170900818c828d7c7d8b7e8376677366313061252692933b9495070069686e786d87868d83827f7a797e648b7d7c444e4d08064801520a0300878d8a78,
  0x8d828170736f7e83747f6686758c87858b7d7c3a03020806453130610709531a1b3e20235c0700818c828d65837e717f7a807b798b7d7c888584313061051110,
  0x8d83828b7d7c3a020307608e093d25929798999a9b2d2e5e02007e74091a09007c7d8b82838d818c797a7f095b21225c090086758c87858b7d7c20235c090068,
  0x8c87857f7a79282c5e2d2f5d090007a90700676670736f868d657e6978688b7d7c87718c83817f7a7924aa3d530805104156121554070087866773667e768c81,
  0x12155402007a797e7567736687868d83827f6907023762091d3d08064606007a7967736687868d83827f69022407033762093d08064607007e8d778b7d7c8381,
  0x7a79677366443a3762093d060700757e1d2406001ea50500797a7f81838c71877c7d8b6878697e658d866f7370666776740207920603a91a253d530805104156,
  0x87868d83827e727f7a790205490b04443a37136204008b7d7c6a8d72966e786d9c08564b140a4e0b0083818c87857f7a7915185408009669786887868d83827f,
  0x6e786d02054907044e010200647e01090100797a7f82838d86877c7d8b0a520f0c51090087868d83827f7a7970736f043a376209065304007c7d8b6596697868,
  0x727e13030300797a7f86878d82837c7d8b085616195403008b7d7c0287858c8381017f7a796339366202006968966e786d8b7d7c03444e05014901008b7d7c96,
  0x2030104010070736f06530404007379777e2892939404579504008c818d83828b7d7c2d2e5e04000201030300
]
private def cert8 : Certificate := ⟨8, 8, 255, 63, 72, 45, [0x135989abc4d5a261213018976c4bae25cc, 0x13f889e3c4f1c278b13c489e204e7e271b, 0x14198a0bc505c282d140a8a0184ff427f6, 0x14430a2145104287e14390a1b850d22834, 0x14690a318518428bd14560a2ac514c28a5, 0x14988a3fc51f428f914708a36851b228d6, 0x14ab8a55452a82938149b8a4d052662932, 0x682b34119a044d00c68043401c52b6295a, 0x684334209a0eed062682db4165a0b0d057, 0x68af34529a26ed1346867b4339a198d092, 0x691d348e5a426d2086903b4635a2dcd162, 0x6985b4c1da5bed2d36945b49fda496d23d, 0x69fe34feda7f4d3f969fc34ce9a65cd317, 0x6a023500da804d4016a0034ffda7fcd3fd, 0x6a063502da814d4096a043501da80cd405, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0e3506da834d4196a0c3505da82cd415, 0x9b534da8e6d44d4216a103507da83cd41d, 0x9b75cdba26dcd36ca9b64cdb1a6d8936a8, 0x9bcd4de5e6f2b37929b844dbca6de136ed, 0x4deae6f5337a89bd34de8e6f41379d], c_8_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close8 : Refutes (946323, 1817504, []) :=
  check_sound (c := cert8) (by decide +kernel)
private def c_9_0 : List Nat := [
  0x729290a7a4a1ab5a5b1f0e461657266263274800a5a299939e859c97919d98968f9290a7a4a18a84726e826c777595709b795a5b1f30434811494a1446310143,
  0x25203255ac01220a31453615150099708a93a9a09e9c97919d98968f729290a7a4a15726626327ae00a5a2816e8482959b8799708a93a9a09e9c97919d98968f,
  0x719290a7a4a1295a5b1f43483b4f15460f55235e5f2415009298a59197a2a1a4a7789971898f798c9b9a6c777595708a82936e846d7f7b9472aaa9a85a5b1fae,
  0x38320aad0900967082909e85a29791a599988f6e9392a7a4a147114b4c141100a2a56d807c8d6f8886738a6e848295729b8399708993a9a09e9c97919d98968f,
  0xf0e4f09009ea992989d9196979ca1a4a78e807f8a848272818d6f888695737ea0839f6e6d7b949070896c78778f71aa9b9a58591f293e4611ab0e134f090f10,
  0x6e8482907209151d2911ab0e4f0f542110440e00a0a992989d8b9e91979ca1a4a78a6e848272967089908f839b81718d6f88869573151d58591f2946091154ab,
  0x9151d1056261000a2a599939e8b9c97919d98968f9290708a6e84829572a7a4a15764651d275859461f1000a98b9e818d6f888695739b9671898f8ca083708a,
  0xa99e8b9c97919d98969290a7a4a17989786e826c77758f708c718d6f888695739b8729151d58591f090e311001323020ab4f1609008b9672708a908fa9a09e0e,
  0xa0a9a29791a599988f729392a7a4a10e266465271000a1a4a79092728f96989d91979c9a9baa0e256263270e00a39c91a69f9d90729492a7a4a16667270e00a0,
  0xa10e10164f20215e5f240e00a0870e15171600a39c91a69f9d906f9492a7a4a11152531b1500a1a4a792936f8f9899a59197a2a8a9aa9a9b191c50511b11009e,
  0xa39c91a69f9d906d9492a7a4a141420c0d00a1a4a792946d909d9fa6919ca3a8a9aa9ea00b0d41420c0b008d6f888695739ba08c9c97919d98968f719290a7a4,
  0x2f1a042e04007e9b836d7b6c75748f6e16080fac2c0800a1a4a79293718f9899a59197a29ea0a9162360612416009c97919d98968f719290a7a4a15e5f241600,
  0x800aa9b9aa39c91a69f9d90709492a7a4a11e5c5d1f08007f808e8a6e8482728d88867370897877957194a09eaaa9a86d7c6c7674936f0e3e0b46084f331115,
  0x6d9392a7a4a10b3f400c0c00a1a4a792936d8f9899a59197a29a9baa73957f808e729ea0a929090e3e0b080a3f400c090073957f806d8e72a07d0e3e0d040608,
  0x393c0c0a0d0f1104080658591f0b00a1a4a79293738f9899a59197a2a8a9aa9a9b282b68692a1100728e7f6f886d807c9473a8873d3a180f00a29791a599988f,
  0x13494a140f00a39c91a69f9d906e9492a7a4a14d4e140f00728e6d807f95730e3e0e006f887c728e6d807f9373aa9b9aa07d9c97919d98968f709290a7a4a10b,
  0x847f726d7b7574956e9b79a07a9c97919d98968f6c9290a7a4a1090b0e0f37102d0102343503010085a0120f0f00a1a4a790926e8f96989d91979c9a9baa0f,
  0x3029a9baa0a080002010707009a9baaa0a77d9d98968f7092900c0a0d04080607590700020c0300010e0200a39c91a69f9d0190739492a7a4a1116a6b2a01,
  0x208010401009b03a0027d079c97919d98968f709290a7a4a1050658591f02000792946d90089d9fa64207
]
private def cert9 : Certificate := ⟨8, 8, 255, 63, 46, 63, [0xa2b04fa827c613de0910848682156104b, 0xc120607c2e3e16950b4705a282d02145b, 0xde286ef437701a5e0d2b8692831d018e6, 0x1048080bc40441ebe0ec70761c3b061d7a, 0x12c28909848442419112f8896c413c2095, 0x18308bea85f522f9917c9896644b24258e, 0x1aac0d3e869f234971a4b0c66063243067, 0x1c898e4406e1437091b840d6846b40359f, 0x1d1e0e8e473c839e21cef8e778723c391b, 0x20048f66879ce3ce41e6e0f36479a83cd3, 0x2155903d481e4408c20449005c8028400c, 0x22709137089b642bf215e10ad0856242ac, 0x240a11ad88d6646ab235411a8c8d4444e4, 0x69bcb4de1a6eed37669ba92088903e4817, 0x69c0b4e01a6fed37e69beb4df1a6f6d37a, 0x69c4b4e21a70ed38669c2b4e11a706d382, 0x69c934e45a720d38e69c6b4e31a716d38a, 0x69f934fc5a730d39769cb34e55a728d393, 0x6a07b5039a81ad3f769fb34fd5a7e8d3f3, 0x6a0bb5059a82ad4146a09b5049a822d410, 0x6a0fb5079a83ad41c6a0db5069a832d418, 0x137159b79cdb45a842d420], c_9_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close9 : Refutes (480904, 2081952, []) :=
  check_sound (c := cert9) (by decide +kernel)
private def c_10_0 : List Nat := [
  0xa0959e98a20907084e0700919371909d9fa19697a0959e98a22927286727002a2ba32c2a009b9ca22c2c00919371909d9fa167a3009a9ba02b2b00999b9e2a2a,
  0x9b9ca2160c009a9ba0150b00999b9e140a002a2707080909008e8f786e71944c090091936e909d9fa19a9ba0999e9ca20c0a0b4e080091936e909d9fa19697,
  0x45120075927e826f89715811000a0b07080c0c008e8f766e6f94460c0091936f909d9fa19697a0959e98a2131112610b000a0b0c140a0091936f909d9fa16114,
  0x1516281400919375909d9fa16d28009b9ca23e16009a9ba03d1500999b9e3c14009798a23b1313009e95a09796a19f9d90759391393a6d1300719276786e7e6f,
  0x1d009a9ba0212000999b9e201f009b9ca2221d008e8f776e709449160015161d1e1500919370909d9fa1641e009798a21f1d009697a01e160095979e1d150014,
  0x9fa16c22009a9ba0372100999b9e3620009b9ca2381f00919374909d9fa19798a296a0959e3334356c1e0074927d816f8570521600080715161d08001d1f201e,
  0x12002a2713141111008e8f89717594661100709276776e7d6f410c00090c0809001112131408161e1f2008008e8f8d7475946b20001f2021221f00919374909d,
  0x796e8470481400081313000a0b151d1213008e8f7d6f7094541200080a1100080b0c0009080c11151d121e1f1308008e8f85707494631300759281826f8d745d,
  0xb000a0b272a150b008e8f7e6f71945a1500131414001415161d1400919372909d9fa1691d009697a02e160095979e2d15009798a22f14001309141300729277,
  0x8789718c73651d00141d1e1400738e797a6e8a724d1e00091d1d00919373909d9fa19798a296a0959e3031326a1d000b091609007392787a6e87714b1600080b,
  0x758e81826f8d745b1f001f0f2021040400719176786e7e6f44210075917e826f897157200080a00f0f001d1e041f007c960404007391787a6e87714a1e007591,
  0xf1e00270128210d2900729177796e84704728007b9601010027280d27007fa00d0d0074918485708b7262280074917d816f85705127008e8f826f7594602200,
  0x28060d0600709176776e7d6f4006001413080b0c0404000a0716041f22291e06201d0f04001b06210600708f76776e7d6f3f21007c9a060600869a1b1b00211e,
  0x748e7d816f85704f030008130c0411270601070a030b0100718f76786e7e6f430b007b9a030300889a250a008e8f816f74945f070008131427010601000813,
  0x6f85705309000908130d0f100e18080091938a7273a16818007fa20e0e0080a2101000759181826f8d745c16008896230b00758f7e826f8971560700839a1806,
  0x1b160802090e0f1002008898241000759381826f8d745e0f0075937e826f8971590e00869c1c0900090d0202007b98020200709376776e7d6f420d0074937d81,
  0x8e7e826f89715509000607040a04000611090600748f7d816f8570500900070401060600030c1115070002040103030083961703000c1104011403120615070b,
  0xd010004030206020086981a06000403140505007c980505000107060e0f040400889c2604000108010004011601000302010901008696190900030c09030075,
  0x50201
]
private def cert10 : Certificate := ⟨8, 8, 255, 63, 146, 19, [0x90a8484c215a10ab08548414820a0104e, 0xa328518c27da13eb090e8486c24321217, 0xb9305c882d22168f0b4685a2c2d121687, 0xd2b0695034a41a500c76063a831d018e6, 0xec10760037821bbf0dde86eec34b41a58, 0x112c080b0405420280ec5076203b0c1d84, 0x12148909c484a242312108907c44b8225a, 0x17cb8be544b2a259312c88963c4b1a258b, 0x18330c194606c2faa17d48be9c5f322f98, 0x1a7b0d3d4696c319318bd0c43c621c30e1, 0x1ad00d67c6b3a359c1aaa8d3e869f234f8, 0x1bd90dd5c6e1437091b840dc146bdc35a1, 0x204e1008c7d563d981e798ec8073c4392a, 0x69bbb4dd9a6ea482e23611152889f642cb, 0x69bfb4df9a6fad37c69bdb4de9a6f2d378, 0x69c3b4e19a70ad38469c1b4e09a702d380, 0x69c8b4e41a71cd38d69c5b4e29a712d388, 0x69fa34fcda7e4d39869cbb4e51a726d392, 0x6a0bb5059a82ad4146a09b4fdda7ecd3f5, 0x6a0fb5079a83ad41c6a0db5069a832d418, 0x1a842d420], c_10_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close10 : Refutes (946323, 1309104, []) :=
  check_sound (c := cert10) (by decide +kernel)
private def c_11_0 : List Nat := [
  0x812900017e01005563560129983401007d9d340056555a63596b512934989f0101007d9c98007d67659b7d007d66649a7d007d6567997d006466987d007d7c7c,
  0x432900736766766c746d6b685e297f40441e174129005e686d6c7671706a65647f3441181a433f00746b766d6c736766291d1e473400645e297f3f8229007f80,
  0x7775732625503f00746f76717073676608092d08006a6564342c34003497340034656496340064659534007f3429290064656a6f71746667735e68413f442919,
  0x6d5d68578302368d0b10330200736766402d41004094400040706f934000406f70924000406c6b914000406b6c9040004067668f400066678e4000766c746d6b,
  0x36100d330200746b6d5d6857838d0b1033310073676670516a65643441379f033603007d9e050073676670516f5265578302373203053102006f516a6564746b,
  0x656a05431718440500746f767170736766191a4405006766777573695d4f500f0300296a65646d5d74716f685734417b7c0183877988898a8b8c029805033130,
  0x6d6b74716f726e6a6564695211133d3b040300566355766c746d6b29625c5e5b696068537b7c0134082a3f26251c02033916052802006667736c6d766b7464,
  0x482010006d6b74716f726e6a1d1f4810006169296278637b7c011b1c3f4a0f00526964656a6e727071766c6d030812143d3b040800777573676669523e3c0408,
  0x78637b7c0102a5080f1038051116153f4a01006a6e727071766c6d7375771146181a4511006d6b74716f726e6a17194511007071766a6e726c6d73757710491e,
  0xa31100116665a21100116566a111006467a01100785e1011420f006a6e726f71746b6d737577024e21234d02006d6c767170726e6a22244d02005c5e5b60695f,
  0x300535e545b5c3827030300737577666703402d2f080300767170726e6a6564777573676669520706092e2c033e3c0403006c6d760711070011a41100116764,
  0x68556a65647671702b2c090500010203006667737071766f7464656a024b23244c0200766c746d6b73676622214c020001020301005f6961291b100f150503,
  0x40008020402005c783a100400010202000904020502006952a5040400838485867a0900060708080006a50700030105060055682b0705050066677305402d05,
  0x1020301006667737071766f7464656a03360d0e370300746b766d6c7367660b0c37030002590301683501000204290502006958a70a05000607a6
]
private def cert11 : Certificate := ⟨8, 8, 255, 63, 86, 34, [0x135789aac4c20260913018974c4ba425ce, 0x14050a0184f1a278b13c389e144e6026b1, 0x14520a28850fc286914190a0c05058282a, 0x147f0a3f051f028f614690a2f4515428a8, 0x68103402c52a62951149b0a4d05260292e, 0x6865b4299a130d08f684334181a0b4d056, 0x68c6345ada2c4d13c68993433da19ad0cc, 0x691e348e5a44ed21969083481da3aad18d, 0x6972b4b71a53ed2916944349fda49ad23d, 0x69a734cdda656d31d698a34c2da614d2f3, 0x6a0034ff9a7fad3fc69fdb4fe9a7f2d3f8, 0x6a04b5021a80ed4066a023500da804d401, 0x6a08b5041a81ed40e6a06b5031a816d40a, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x6a10b5081a83ed41e6a0eb5071a836d41a, 0x9b99cdcc66e2b37139b884dc3e61a930bf, 0x9bf04df766f3b379c9bcccddd66e6f3736, 0x9c024e00a6fff37ed9bf5cdfa26fcb37e2, 0x9c32ce096704938219c07ce03670153807, 0x9c65ce1ca70e338709c37ce1ba70d73868, 0x4e442721d38eb9c6ace35271a338ce], c_11_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close11 : Refutes (946323, 63920, []) :=
  check_sound (c := cert11) (by decide +kernel)
private def c_12_0 : List Nat := [
  0x20882000205b5a872000205a5b86200020565585200055568420005758655d5e675c664c590d1f1d1e3d0d005758655f6063616454565b555a3b3c201f3d1f,
  0x26b246c1f6d6e21223e02004353444d590e0d240206005758655c5e665d674059020504032702005758655f606354565b555a2526060527050064615f200606,
  0xa2e1000554573280f005a5554020d06320e005b5654636064615f6558570206331112340d00665c675e5d6558570f103406005758655d5e675c66435344060d,
  0x439161838040063605f5b5654665e5c1738150400465947424e41016f07082303005758655c5e665d673f59010504032701005a5554665c675e5d6558572c09,
  0x7071051738721b1c3a01006558574e64615f665e5c5b565470713936181b387205005758655d5e675c6654555a0437151639040054565b5f61645d5e67575865,
  0x485259504b4e4a6f7d78052b1a143007004f59514b4e4a6f13193005000f010201005758655d5e675c6654565b5f606347594a62414e42452910010304233108,
  0x5249534859471a2b10081200665c675e5d655857111b1c3a1100544e7071723511004b4e4a525951495348010d73757a7c7710072f686904301a192b0f004953,
  0x5758655d5e675c66051f1d1e3d05004b4e4a665c675e5d6558570f010d043011137f1f15121d1e3d13006a7e797b15004a4e4b5951010d0430116b19121300,
  0x605f01665e5c5b56540b092d09004b4e4a5950495348010d136f050f6b1230142b1003010049534859504b4e4a010d13056f0f7815102a2b1214300f00747615,
  0x20503072b0102005259504b4e4a6f1a14300700027903157b0703005a555473757a7c7701070d0632060054565b5d5e67015f6164575865092e0c0a2d010063,
  0x259524953480401111a2b0501005758655d5e675c665159191f1d1e3d0500026b6a04000e4a4e4b03300300020403000602020048534903026b2a0200495348,
  0x36b020003020182010006010581010001058006000173050005520403591a030006485349052b050003040505000147040359080600030211040003010100,
  0x102048301
]
private def cert12 : Certificate := ⟨8, 8, 255, 63, 63, 39, [0x139809c304d5e26ae135689ab04c0625cc, 0x14170a0b4500c27f113c589e284f122788, 0x14540a29c514c28a5143f0a1a45060282f, 0x149a0a4cc52642931147d0a3e451a428bd, 0x686634249a10ed086682db403052aa2954, 0x68c6b461da2dcd16368b1344dda262d0d9, 0x6940349fda478d2396909b4821a40ed1ab, 0x69fcb4fe1a674d317698634c2da5bed28b, 0x6a00b5001a7fed3fe69feb4ff1a7f6d3fa, 0x6a04b5021a80ed4066a02b5011a806d402, 0x6a08b5041a81ed40e6a06b5031a816d40a, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x986a35085a840d41f6a0eb5071a836d41a, 0x9b70cdb7e6d8736c29b5fcdaf661b730d5, 0x9ba5cdd2a6e9337479ba34dc8e6dcb36e4, 0x9bc54ddc26edf376d9bb64ddae6ed33768, 0x9beccdf626fab37d29be7cde4a6f23378d], c_12_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close12 : Refutes (946323, 1686432, []) :=
  check_sound (c := cert12) (by decide +kernel)
private def c_13_0 : List Nat := [
  0x290e00675655535c504e514d6c0d0f0e3d1d1710310d0054525c4f4e514d6c1b150e310e0055535b504e514d6c1c160f300f0054525b4f4e514d6c1a140d300d,
  0x63612f2e0c110066605f6459625a58656361123534130f00555c5345444e514d5060434756460d6c70797b7d7f80810e696a1d17223111056b24050057487082,
  0x2d0c03005c5247464c564b66605f5e595715252b110b032d02020047464c564b6542252b02020042605f6664445e59576549030b09232d0803006459625a5865,
  0x3e3f2108006258645a59656361404121080070727405004e514d5c544c564b6c0d70797b7d7f80810e050f02311b2b03020061636557595e585d5f6066110b2c,
  0x393a1905004c564b02687c2a70787a02004c564b6c027e757d0508092b03787a020055504e514d5c530275056c1d103117090061636557595e585d5f60660820,
  0x9060728060009870900095a5986090009595a8509000958578409005758830900050905006163650257585d595e5f60661838371909006258645a5902656361,
  0x5702516d6e6f3607004544054e514d223106040400435c0407040061636557595e585d0f323313070061636557585d595e06272607060066605f656361645a59,
  0x59625a586563610301220a3c3b1f0600425c010601000409090007090900024b564c555c1d68772a76707173090066605f6459625a58656361071e3c3b1f0700,
  0x102080100015404025c1b020004070200094b564c012b0100030101000544514501220201005102575f60664a5c0a6d6e061e6f360200054451454a5c64
]
private def cert13 : Certificate := ⟨8, 8, 255, 63, 46, 34, [0x138c09ac04d5826081301897684bb025cc, 0x14030a0144fe227f013c609e204e60271a, 0x14528a1f850fa286914340a0c4505a280b, 0x14988a3f451f228d214688a2f4517828a9, 0x6847b421da10cd05b682b340ada0182935, 0x68c6345ada2d0d16368b1344dda262d0cb, 0x6940349fda472d2106906b4821a40ed18d, 0x6988b4c31a616d30a696e34b65a510d285, 0x69ff34ff5a7f8d3fb69fd34fe5a7f0d314, 0x6a0335015a808d4036a0135005a800d3ff, 0x6a0735035a818d40b6a0535025a810d407, 0x6a0bb5055a828d4136a0935045a820d40f, 0x9b8435085a840d41e6a0e3506da832d418, 0x9bb74dcc26e5f372c9b954dc3a6e193709, 0x9beacde666f3137969bcacde526f253791, 0x9bf0cdf7a6fbb37db9bed4df666fb137d6, 0x4e00a700337fe9bfdcdfe26fcd37e4], c_13_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close13 : Refutes (946323, 1041568, []) :=
  check_sound (c := cert13) (by decide +kernel)
private def c_14_0 : List Nat := [
  0xb070a320700515b505760594f564e71152f111b2d110058605a4f564e151f2d1500676a6d5d5f685e6b64666f43264645272600625d635e5c6d6a6743442743,
  0x1d753c0b006a6159685f625d5c6f66641e1c4240230b00515b505761594f564e717211070a30121c2e0a0058615a4f564e16202e0a005e5f6b6c6d7060616e6f,
  0x614d0712090805323a0405006265693312120011821200115f5e811100115e5f801100115d5c7f11005c5d7e110060706169656266595c5626250a0b1c477374,
  0x635e5c6d6a670b04260a3d3e1a05005456554e4f2e39040400676d6a635e614d625c685f5d6f6664071209060531043a3b100400676a6d6f64666b5f5e625d5c,
  0x21238030200666a4c696562078402033302005e5f6b6c6d7060616e6f0f0c0e3706007061606f6466685f5d6965626a57260a250b040519133f47140500625d,
  0x797c0200050101005d5f6864666f4c616265695c5e636a676d525b5350510230350706120809033138010d360100118308005150535b526965626a4c30350706,
  0x3006f66646d6a676b5f5e292a4a0600685f625d5c6f6664424023050064666f5c5d625f68586a18023f3d1903006158720a167d020200535b523476777a787b,
  0x58625d635e5c6d6a6702173d3e1a020003056265694b0500010505005e5f6b6e6f706c6d6061282b2c4a0500010303005c5e635a616a676d2a03042205200648,
  0x30102676a6d24010004015c5d6240010004015c5e63410300025a03016120010005035d5f68490300050164666f290500025a05016621040002040200660105,
  0x0
]
private def cert14 : Certificate := ⟨8, 8, 255, 63, 45, 36, [0x135609a8c4c1826081301897544ba225cc, 0x141689e4c4f24278813bf89adc4d6c26b0, 0x14438a20c50fc287d14390a1b850d22868, 0x14690a344518c28c2145e8a2f0515228a5, 0x14a58a4d452622928147e8a3e451b628d7, 0x682db4169a018d00b14af8a57852b02954, 0x68b9b45ada2d0d1376898b425da11ed087, 0x6969b4a15a500d27f691cb4835a40ed18d, 0x6997b4c71a628d311698634c2da5b2d2d4, 0x69fe34feda7f4d3f969fc34cfda66ed334, 0x6a04b5021a80ed4046a01b5009a802d3fd, 0x6a08b5041a81ed40e6a06b5031a816d40a, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x6a10b5081a83ed41e6a0eb5071a836d41a, 0x9bbecddea6e6b36f79b7b4dbce6de336cf, 0x9be2cdf0a6f7f37a49bd1cde7e6f39377f, 0x9be64df2a6f9337c8], c_14_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close14 : Refutes (946323, 2090144, []) :=
  check_sound (c := cert14) (by decide +kernel)
private def c_15_0 : List Nat := [
  0xa9469586461b37326004f974264aaf569b46a6590083260594597064c388b80b14a8ca8970b965b7cb00a92eb4d995ead364ccb970172f5c,
  0x4a3450090f5e41930273f2e54ea31220400a92eb4d98e2c3f7711d30622008b3620054975a6cca6f932710200479c50c14014ead79936b4b,
  0x1024c13765163c18711b01227467711d152270d8033acc80333656a320254dd264048832604e7e5caa31228580a4fe7cba132557ab4c524,
  0x4e340808928d5a5a68051a561e497aee23a9d20d190674d975c70a9a013e5d0992abd5a6b97935c01dc475629517b25e5bbb7cd190674d9b,
  0x462c49a026530d0dc43009f2e84c955ead3489468d009b826009a6cade98026992f726009a5ccda9804a9bb1300b0e2a4bad36657ab4c0a6,
  0xad36657ab4d5ac1e20006b450d880c02748832605a1029195b2884007f064c09d22d6013991e72ba04007d45fce81260bc7b20b172a5041d,
  0x4080020608053ab5e54ca12e7d1a5604033c7c20301525d69b32bd5a6810841001cce0420100a756bca99425cfa34ac081ca550f1002a4b,
  0x51890309802e6479c8e808028d2b13814683260120611191b288200a409f071a10002a756bcc9b5a5d460c4983001810200ea23b850d41c,
  0xe2040469d024c17c042a323a3066ce0404e8d064c0028c8d944040419302ca20e01f4193027028c117600b991e723a0300b14a8be832604e,
  0x4020a8d2b048080020c0800209704001228105388010004c04013a33d79064c0056295108b830722751811a64626
]
private def cert15 : Certificate := ⟨7, 7, 127, 63, 54, 26, [0x138909c444e1e270c135809ab04c0625da, 0x14348a0c4505a278c13c409cf84e6a2730, 0x14988a3f451f228d2145e8a2a4514a287e, 0x68463421da10cd05b680634029a00e2935, 0x68c6b45ada2d0d16368b1344dda262d08f, 0x6942b4a01a4fed239690834835a410d207, 0x69fc34c51a622d30c6985b4b71a5b2d288, 0x6a00b5001a7fed3fd69fe34feda7f4d3f9, 0x6a05b5029a812d4086a03b5011a806d402, 0x6a0a3504da824d4106a07b5039a81ad40c, 0x6a1035079a838d41b6a0cb5061a82ed415, 0x9bb74dcc26e5f372e9b964dcae6e553708, 0x9bdc4deda6f6737779bbb4ddd26ee5376f, 0x9c244e1167085383f9c1e4e07a703b381a, 0x13849], c_15_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close15 : Refutes (946323, 1029280, []) :=
  check_sound (c := cert15) (by decide +kernel)
private def c_16_0 : List Nat := [
  0x30edc972e038eacbb3467c31b1e2ebbf73a705d080ddbfae2c9030e7d3b72eae7c397442151200810071d597668cf86063c5d77ee427c221,
  0x2c54071d18f9ead3862e5c9d39706cdcb2200100a1011b355af0ae44932a01d541009801335812e0406edfd71648d873e9db97573e1cba21,
  0xebbf72d5638580a3aeb419d024c8c308a8717dcd870112dc0972b3452e84f142802f6b2854a00e1cba62c9170e7d3b71e8d9bb7f54455a35,
  0xec2922f0e1c046c1069d28b7e1dab39a3eba860a250ebc5f6143806edfd716485873e9db97573e1cba0b1eb960e16038eacbb3467c30b1e2,
  0xc39f46ccbab8f0e5d0209509840401cf565dba73e18393175dfb94a71010046cd3a941af0a4498071184020406ba9069cf8b7e1dab39a38b,
  0x1e1006ba1d77eed9a31edd39f0c4c98ba72e038381081841260c498101435f1d18f9ead386265c9d39701c1c0840cc9993100376feb8b1c1,
  0xd1b26efd71334995561040c741033e8028201af7ddd9a31edd39f0c4c98ba72e0408b0624c300d7bec6cd18f6e9cf86164c5d397018355ac,
  0xb03058301b3463dba7382c31f262e9cb80178f4d0201d77ee026410304000f0e5d32658f874eae78f4717cfcd0301c3974c592061cfa76e3,
  0x89840e7d3b5881000b16389840e7d1b180400081eedfd490201c7463e7ab481c3132e4e9cb80364cc982000ee8203ac801000cc0301ac082,
  0x8041f0e5d0981000b164
]
private def cert16 : Certificate := ⟨7, 7, 127, 63, 35, 30, [0xb450515827bc121a090b042ac214c104b, 0xf5d8695c34a618e80c718607c2e3e168e, 0x12130908844be225b1048080bc40561ec0, 0x1a4b8d2586330306717cc8be4c4b24258e, 0x1c880e42c7214370a1ad08d3e8693e349c, 0x21558f66879b83cd91e6a0f34c73c83913, 0x23511139089c244dc226d90ad0856242ac, 0x69ba9205c9028480f240711aac8d5046a3, 0x69beb4df1a6f6d37a69bcb4de1a6eed376, 0x69c334e15a708d38369c134e05a700d37e, 0x69c734e35a718d38b69c534e25a710d387, 0x69cc34e5da72cd39569ca34e4da724d390, 0x6a0735035a7eed3f569fa34fcda7e4d3f1, 0x6a0c3505da82ad4146a09b5049a820d40f, 0x4dbf26db4d4206a0f35071a836d419], c_16_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close16 : Refutes (480904, 1029280, []) :=
  check_sound (c := cert16) (by decide +kernel)
private def c_17_0 : List Nat := [
  0xf7cf979dbb314ccf98f9d3d00e80abbb367918b66df3cb9fbe3e840914c839f1003367998b66df3d3b78ebdf1e5d3af864d5bdf3f3e8201f,
  0xd5bda352045b0901eb8fbe7cbcedd98a467cc2c48a6420055dc20e87161c066cf2316cdbe7a76f1d7be3cba75f0c9ab7b0622c6321603d71,
  0xf3d3b78ebdf1e5d3af864d5bddbc3671e8a01bac09f834480f5c7df3e5e76ecc5273e612387b61203367938b66df3d3b78ebdf1e5d3af864,
  0xdbb314dcf990a2862004dd166d49bf2e75cbd2b04cad5e4615e1db8812cc306019b3cbc5b36f9e5cfdf1f5537061464d3d0c03367978b66d,
  0xc9ab7b8725cc3a1803d71f7cf979dbb314acf98a96742c0081620066cf3716cdbe7a76f1d7be3cba75f0c9ab7c1848d2431603d71f7cf979,
  0xe1af4e29d971f8edd13448aa06800c20686013b45cbd2b04ca75e42e6e1c680dd7440b282000b182c066cf2b16cdbe7a76f1d7be3cba75f0,
  0x56b02055a0c07ae3ef9f2f3b76628f9f30206b41001a38680e9d7be3cb3b169d7c326ade1b8f3f59b3ecdbe6325891538e01ef9f20dbf564,
  0x7a48604000440300044820004101012b44fa11e9c89946e2a521c100dc186d20404080040c100cd9e3e2d9b7cf4ede3af7c7974ebe19356f,
  0x20737459b526fcb02cc08002100800828284016f712161407ae3ef973f3b7662979f36eb664d13
]
private def cert17 : Certificate := ⟨7, 7, 127, 63, 37, 27, [0xa2d8515827bc1219090c0485c242c10a6, 0xd2a8695034a6171f0b4685a302d16168a, 0xec3076143b081d830ddc06b7035ae1a56, 0x112f0897444b8225b1017080b44058202b, 0x12c8896404b1e258e12128909048462422, 0x1c850dc286b4234a21a4b8d25862202fab, 0x20018f66879be3cd41e698e790722c390b, 0x22739137089b642b7215610aac801e4004, 0x69bb34dd49034480f240711ab88d4646a2, 0x69bfb4df5a6f8d37b69bd34de5a6f0d377, 0x69c534e25a710d38769c334e15a706d381, 0x69cbb4e51a724d39169c834e3da71ad38b, 0x69fbb4fd9a7ead3f469f9b4fc9a7e2d398, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0eb5071a834d4196a0c3505da82cd415, 0x9b47b5085a840d41f], c_17_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close17 : Refutes (480904, 1686432, []) :=
  check_sound (c := cert17) (by decide +kernel)
private def c_18_0 : List Nat := [
  0x4408800a532590284c8009d168478d467cd58b4a140111f54ab593d720025cca5122c98f3a6cfa2a482a503c780a11e546894a64b56a47a9,
  0x8b4a64b0c14c040264d030a028cf9a4c204004f113004e549c24c013932b013004e345be4c0458d78980a8408006721d3e76d1a97423c818,
  0x90ca4c49d1e2d2992c3840264d0302002870a025cca51234a8f426cfa24c4203c1c38093127478b4a64b3a7c39300ddb357cd24329312747,
  0xa61848a381c04b994a2c79d124cd9f4430c469458601423ca8d1294c969920b0c0214882e61b8034c91138140347cd5bc80a1c301303c080,
  0x992d8af2a20010730dc05ba6c3dbb81c058b368380201428076f9d487ee61b8a604287443c40d38140429101dbe74487221001e487ae61b8,
  0x74f9db46a611040c08c9a060800784048482414005710dc81380401002040080a1404b99482c58f3a2499b3e8965cc0a8501423ca8d102d2,
  0xc140021e40e020010f060028204025cca5163ce89259c8
]
private def cert18 : Certificate := ⟨7, 7, 127, 63, 38, 23, [0x13c609e204e60270c135809ab04c0625cc, 0x14548a29450fc286914188a0b4500c27f1, 0x680634018526a2931147e8a3e451a428bd, 0x68b5b45a1a2c6d162689bb44c5a118d086, 0x693fb48e5a420d20d69043481da31ad187, 0x6988b4c31a616d2dc696cb4a21a50ad280, 0x6a00b5001a7fed3fb69fd34fe5a7f0d314, 0x6a04b5021a80ed4066a02b5011a806d402, 0x6a0935041a81ed40e6a06b5031a816d40a, 0x6a0e3506da832d4186a0bb5055a828d413, 0x9bd34dda26ecf37649bb14dd01a840d41e, 0x9c1b4e0ce706137d19be84df3a6f9937c9, 0x270753839], c_18_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close18 : Refutes (946323, 1033376, []) :=
  check_sound (c := cert18) (by decide +kernel)
private def c_19_0 : List Nat := [
  0xad66e4d9d6a657a756f48a03949160c490e012e2b2c0a71a901830e26402b59b92e6d299469d5bcd0a326654a00af32d4e9b72cd668d4ab4,
  0xa5365dcb35952b1a20050877aad3af32d4e9b72cd6281c2884a98485015acdc973694ca33e85f221d1a4121c058a36ea52b966b275024880,
  0x9b4a65179540e436701010050285015acdca552dd1b11aac18b0a7d0be4c70544205366e54280ad66e52a96e8d89f42f8818b168d10028cc,
  0x70e4c020014081015acdca552dd1b13e85f7f2a0013a081a042100808129fd1994a6cbb966b013a78f840401f3d8129f9a3a04080ad66e4b,
  0x9342ac18b0a9de2e0c20544407ae5e481808f545880a02ac40e18200af32d4e9b72cd670e4c030004102015acdc9b3ad4caf76f5f9f40b19,
  0x40406b59b860080040e8d4b0e8100040e954b6ec200020c180ad66e4b9b4a651
]
private def cert19 : Certificate := ⟨7, 7, 127, 63, 27, 26, [0x14168a090501627f113c609dfc4d6025d1, 0x146b8a348517a28a9144e0a20c50dc2831, 0x14ac0a5505296293514988a4a051fa28f9, 0x68b9b458da2c4d1376843b4219a0b6295f, 0x690db4861a420d20d69043481da31ad176, 0x696cb4b51a5a6d293694834a01a4fed239, 0x699a34c7da638d3146988b4c31a616d2dc, 0x6a0135005a7fad3fc69fc34d09a67ed337, 0x6a0535025a810d4076a0335015a808d403, 0x6a0935045a820d40f6a0735035a818d40b, 0x6a0d35065a830d4176a0b35055a828d413, 0x9b90b5085a840d41f6a0f35075a838d41b, 0x9c07cdc9e6e4d3723], c_19_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close19 : Refutes (946323, 2081952, []) :=
  check_sound (c := cert19) (by decide +kernel)
private def c_20_0 : List Nat := [
  0x8ea967c218b108b0ce3c4080862c6aa6fb6cbaba0a0904442c0967c1d7e482ca2bb8a10d2c3280a608de7709e530a0ca,
  0x10012393410011f7b310079fc8402379d0fc243003ec300381fe830037e0e4300379de0301d7b70c0282080a2bba49ad,
  0x80042080a2bb9f82c7a9967c021945470808de91f76eae84931c200269c6c120100304102eae81010401361001248f5,
  0x102068aee1c10030a49ad5c20030a39aa5840030659f018302aa6fb6c0aeae80586470c0081862c45
]
private def cert20 : Certificate := ⟨6, 6, 63, 63, 28, 20, [0x681f8a56052a8294b147e8a3e451e026b0, 0x6977b4b9da5c8d2dc696cb4b51a5a6d086, 0x69a534d09a67ed337699a34cbda65cd2f2, 0x6a083503da81cd40d6a05b4ff5a7f6d34d, 0x6a0c3505da82cd4156a0a3504da824d411, 0x6a103507da83cd41d6a0e3506da834d419, 0x9bdc4ded66f3b379c9bcccde5a6f26d421, 0x9cc7cdefe6f7d37bb], c_20_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close20 : Refutes (480904, 2065568, []) :=
  check_sound (c := cert20) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem closes : Batch keys :=
  batch_cons close0 (batch_cons close1 (batch_cons close2 (batch_cons close3 (batch_cons close4 (batch_cons close5 (batch_cons close6 (batch_cons close7 (batch_cons close8 (batch_cons close9 (batch_cons close10 (batch_cons close11 (batch_cons close12 (batch_cons close13 (batch_cons close14 (batch_cons close15 (batch_cons close16 (batch_cons close17 (batch_cons close18 (batch_cons close19 (batch_cons close20 empty_batch))))))))))))))))))))

end Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 :=
  Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4.closes
