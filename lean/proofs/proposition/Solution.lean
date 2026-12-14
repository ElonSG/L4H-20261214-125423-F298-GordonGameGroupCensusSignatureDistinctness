import Target


private def boundedOrder (G : CensusGroup) (accept : Fin G.order → Bool)
    (x : Fin G.order) : Option ℕ :=
  (List.range (G.order + 1)).find? (fun k => decide (0 < k) && accept (G.power x k))

private theorem boundedOrder_correct (G : CensusGroup) (accept : Fin G.order → Bool)
    (S : Set (Fin G.order)) (hS : ∀ x, accept x = true ↔ x ∈ S)
    (x : Fin G.order) (hasOrder : (boundedOrder G accept x).isSome = true) :
    G.orderModulo x S = (boundedOrder G accept x).getD 0 := by
  cases found : boundedOrder G accept x with
  | none => simp [found] at hasOrder
  | some k =>
    have atK := List.find?_some found
    have hk : 0 < k ∧ G.power x k ∈ S := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, hS] using atK
    have hbound : k ≤ G.order := by
      have := List.mem_of_find?_eq_some found
      simpa [Nat.lt_succ_iff] using this
    change sInf {n | 0 < n ∧ G.power x n ∈ S} = k
    apply le_antisymm (csInf_le' (s := {n : ℕ | 0 < n ∧ G.power x n ∈ S}) hk)
    apply le_csInf ⟨k, hk⟩
    intro n hn
    change 0 < n ∧ G.power x n ∈ S at hn
    by_contra! hlt
    obtain ⟨_, j, hj, he, earlier⟩ := List.find?_eq_some_iff_getElem.mp found
    have eqIndex : j = k := by simpa using he
    have hbefore := earlier n (by omega)
    simp [hn.1, (hS _).mpr hn.2] at hbefore

private def basicCode (G : CensusGroup) : Bool × List Nat :=
  (decide (∀ a b : Fin G.order, G.advance a b = G.advance b a),
    (List.range (G.order + 1)).map fun k =>
      (Finset.univ.filter (fun x : Fin G.order =>
        boundedOrder G (fun y => decide (y = G.identity)) x = some k)).card)

private theorem setCount (p : α → Prop) [Fintype α] [DecidablePred p] :
    {a | p a}.ncard = (Finset.univ.filter p).card := by
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext a
  simp

private theorem orderModulo_eq_iff (G : CensusGroup) (accept : Fin G.order → Bool)
    (S : Set (Fin G.order)) (hS : ∀ x, accept x = true ↔ x ∈ S)
    (x : Fin G.order) (hasOrder : (boundedOrder G accept x).isSome = true) (k : ℕ) :
    G.orderModulo x S = k ↔ boundedOrder G accept x = some k := by
  rw [boundedOrder_correct G accept S hS x hasOrder]
  cases found : boundedOrder G accept x with
  | none => simp [found] at hasOrder
  | some v => simp

private theorem orderCount_correct (G : CensusGroup)
    (allOrders : ∀ x, (boundedOrder G (fun y => decide (y = G.identity)) x).isSome = true)
    (k : ℕ) :
    G.orderCounts k = (Finset.univ.filter (fun x : Fin G.order =>
      boundedOrder G (fun y => decide (y = G.identity)) x = some k)).card := by
  unfold CensusGroup.orderCounts
  convert setCount (fun x : Fin G.order =>
    boundedOrder G (fun y => decide (y = G.identity)) x = some k) using 2
  ext x
  exact orderModulo_eq_iff G (fun y => decide (y = G.identity))
    {G.identity} (by simp) x (allOrders x) k

private theorem basicCode_agrees (G H : CensusGroup) (h : G.EqualSignatures H)
    (horder : G.order = H.order)
    (gHas : ∀ x, (boundedOrder G (fun y => decide (y = G.identity)) x).isSome = true)
    (hHas : ∀ x, (boundedOrder H (fun y => decide (y = H.identity)) x).isSome = true) :
    basicCode G = basicCode H := by
  unfold basicCode
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simpa [CensusGroup.IsAbelian] using h.1
  · apply List.ext_getElem
    · simp [horder]
    · intro n hnG hnH
      simpa only [List.getElem_map, List.getElem_range, ← orderCount_correct G gHas,
        ← orderCount_correct H hHas] using congrFun h.2.2.1 n


private theorem derived_eq_of_certificate (G : CensusGroup) (T : Finset (Fin G.order))
    (hId : G.identity ∈ T)
    (hMul : ∀ a b, a ∈ T → b ∈ T → G.advance a b ∈ T)
    (hInv : ∀ a b, a ∈ T → G.IsInverse a b → b ∈ T)
    (hAll : ∀ x, G.Commutator x → x ∈ T)
    (hGen : ∀ x, x ∈ T → x = G.identity ∨ G.Commutator x) :
    G.derived = (T : Set (Fin G.order)) := by
  ext x
  change x ∈ ⋂₀ {S | G.IsSubgroup S ∧ {z | G.Commutator z} ⊆ S} ↔ x ∈ T
  rw [Set.mem_sInter]
  constructor
  · intro h
    exact h T ⟨⟨hId, (fun a ha b hb => hMul a b ha hb), (fun a ha b => hInv a b ha)⟩, hAll⟩
  · intro hx S hS
    rcases hGen x hx with h | h
    · subst x
      exact hS.1.1
    · exact hS.2 h

private def cosetCode (G : CensusGroup) (T : Finset (Fin G.order))
    (x : Fin G.order) : Finset (Fin G.order) :=
  T.image (G.advance x)

private def leastCode (G : CensusGroup) (T : Finset (Fin G.order))
    (x : Fin G.order) : Bool :=
  decide (∀ y : Fin G.order, y < x → cosetCode G T y ≠ cosetCode G T x)

private theorem cosetCode_correct (G : CensusGroup) (T : Finset (Fin G.order))
    (hD : G.derived = (T : Set (Fin G.order))) (x : Fin G.order) :
    G.coset x = (cosetCode G T x : Set (Fin G.order)) := by
  ext y
  simp [CensusGroup.coset, hD, cosetCode, eq_comm]

private theorem leastCode_correct (G : CensusGroup) (T : Finset (Fin G.order))
    (hD : G.derived = (T : Set (Fin G.order))) (x : Fin G.order) :
    leastCode G T x = true ↔ x ∈ G.cosetLeaders := by
  simp [leastCode, CensusGroup.cosetLeaders, cosetCode_correct G T hD]

private def quotientCode (G : CensusGroup) (T : Finset (Fin G.order)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun x => leastCode G T x = true ∧
    boundedOrder G (fun y => decide (y ∈ T)) x = some k)).card

private theorem quotientCode_correct (G : CensusGroup) (T : Finset (Fin G.order))
    (hD : G.derived = (T : Set (Fin G.order)))
    (hOrder : ∀ x, (boundedOrder G (fun y => decide (y ∈ T)) x).isSome = true)
    (k : ℕ) :
    G.quotientOrderCounts k = quotientCode G T k := by
  unfold CensusGroup.quotientOrderCounts quotientCode
  convert setCount (fun x => leastCode G T x = true ∧
    boundedOrder G (fun y => decide (y ∈ T)) x = some k) using 2
  ext x
  simp only [Set.mem_ofPred_eq, leastCode_correct G T hD]
  exact and_congr_right (fun _ => orderModulo_eq_iff G (fun y => decide (y ∈ T))
    G.derived (by simp [hD]) x (hOrder x) k)


private def candidateDerived (G : CensusGroup) (z : Fin G.order) : Finset (Fin G.order) :=
  {G.identity, z}

private def inverseCode (G : CensusGroup) (a b : Fin G.order) : Bool :=
  decide (G.advance a b = G.identity ∧ G.advance b a = G.identity)

private theorem derived_pair_certificate {G : CensusGroup} (z : Fin G.order)
    (hMul : ∀ a b, a ∈ candidateDerived G z → b ∈ candidateDerived G z →
      G.advance a b ∈ candidateDerived G z)
    (hInv : ∀ a b, a ∈ candidateDerived G z → inverseCode G a b = true →
      b ∈ candidateDerived G z)
    (hAll : ∀ a b a' b', inverseCode G a a' = true → inverseCode G b b' = true →
      G.advance (G.advance (G.advance a b) a') b' ∈ candidateDerived G z)
    (hz : G.Commutator z) :
    G.derived = (candidateDerived G z : Set (Fin G.order)) := by
  apply derived_eq_of_certificate G (candidateDerived G z)
  · simp [candidateDerived]
  · exact hMul
  · intro a b ha hab
    exact hInv a b ha (by simpa [inverseCode, CensusGroup.IsInverse] using hab)
  · rintro _ ⟨a, b, a', b', ha, hb, rfl⟩
    apply hAll a b a' b'
    · simpa [inverseCode, CensusGroup.IsInverse] using ha
    · simpa [inverseCode, CensusGroup.IsInverse] using hb
  · intro x hx
    simp only [candidateDerived, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr hz

private def inverseOf (G : CensusGroup) (a : Fin G.order) : Fin G.order :=
  ((List.finRange G.order).find? (inverseCode G a)).getD G.identity

private theorem commutators_in_candidate {G : CensusGroup} {z : Fin G.order}
    (unique : ∀ a b, inverseCode G a b = true → inverseOf G a = b)
    (checked : ∀ a b, G.advance (G.advance (G.advance a b) (inverseOf G a))
      (inverseOf G b) ∈ candidateDerived G z) :
    ∀ a b a' b', inverseCode G a a' = true → inverseCode G b b' = true →
      G.advance (G.advance (G.advance a b) a') b' ∈ candidateDerived G z := by
  intro a b a' b' ha hb
  simpa only [unique a a' ha, unique b b' hb] using checked a b

private theorem derivedRow37 :
    censusRow37.group.derived = (candidateDerived censusRow37.group (8 : Fin 16) : Set (Fin censusRow37.group.order)) := by
  refine derived_pair_certificate (G := censusRow37.group) (8 : Fin 16) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · refine commutators_in_candidate ?_ ?_
    · decide +kernel
    · decide +kernel
  · exact ⟨(1 : Fin 16), (4 : Fin 16), (3 : Fin 16), (12 : Fin 16), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

private theorem quotientRow37 : censusRow37.group.quotientOrderCounts 4 = 4 := by
  rw [quotientCode_correct _ _ derivedRow37 (by decide +kernel)]
  decide +kernel

private theorem derivedRow39 :
    censusRow39.group.derived = (candidateDerived censusRow39.group (8 : Fin 16) : Set (Fin censusRow39.group.order)) := by
  refine derived_pair_certificate (G := censusRow39.group) (8 : Fin 16) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · refine commutators_in_candidate ?_ ?_
    · decide +kernel
    · decide +kernel
  · exact ⟨(2 : Fin 16), (4 : Fin 16), (10 : Fin 16), (12 : Fin 16), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

private theorem quotientRow39 : censusRow39.group.quotientOrderCounts 4 = 0 := by
  rw [quotientCode_correct _ _ derivedRow39 (by decide +kernel)]
  decide +kernel

private theorem derivedRow40 :
    censusRow40.group.derived = (candidateDerived censusRow40.group (4 : Fin 16) : Set (Fin censusRow40.group.order)) := by
  refine derived_pair_certificate (G := censusRow40.group) (4 : Fin 16) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · refine commutators_in_candidate ?_ ?_
    · decide +kernel
    · decide +kernel
  · exact ⟨(1 : Fin 16), (2 : Fin 16), (1 : Fin 16), (6 : Fin 16), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

private theorem quotientRow40 : censusRow40.group.quotientOrderCounts 4 = 0 := by
  rw [quotientCode_correct _ _ derivedRow40 (by decide +kernel)]
  decide +kernel

private theorem derivedRow41 :
    censusRow41.group.derived = (candidateDerived censusRow41.group (12 : Fin 16) : Set (Fin censusRow41.group.order)) := by
  refine derived_pair_certificate (G := censusRow41.group) (12 : Fin 16) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · refine commutators_in_candidate ?_ ?_
    · decide +kernel
    · decide +kernel
  · exact ⟨(1 : Fin 16), (4 : Fin 16), (3 : Fin 16), (4 : Fin 16), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

private theorem quotientRow41 : censusRow41.group.quotientOrderCounts 4 = 4 := by
  rw [quotientCode_correct _ _ derivedRow41 (by decide +kernel)]
  decide +kernel


private def listedCodes : List (ℕ × Bool × List ℕ) := [
  (2, true, [0, 1, 1]),
  (3, true, [0, 1, 0, 2]),
  (4, true, [0, 1, 1, 0, 2]),
  (4, true, [0, 1, 3, 0, 0]),
  (5, true, [0, 1, 0, 0, 0, 4]),
  (6, true, [0, 1, 1, 2, 0, 0, 2]),
  (6, false, [0, 1, 3, 2, 0, 0, 0]),
  (7, true, [0, 1, 0, 0, 0, 0, 0, 6]),
  (8, true, [0, 1, 1, 0, 2, 0, 0, 0, 4]),
  (8, true, [0, 1, 3, 0, 4, 0, 0, 0, 0]),
  (8, true, [0, 1, 7, 0, 0, 0, 0, 0, 0]),
  (8, false, [0, 1, 5, 0, 2, 0, 0, 0, 0]),
  (8, false, [0, 1, 1, 0, 6, 0, 0, 0, 0]),
  (9, true, [0, 1, 0, 2, 0, 0, 0, 0, 0, 6]),
  (9, true, [0, 1, 0, 8, 0, 0, 0, 0, 0, 0]),
  (10, true, [0, 1, 1, 0, 0, 4, 0, 0, 0, 0, 4]),
  (10, false, [0, 1, 5, 0, 0, 4, 0, 0, 0, 0, 0]),
  (11, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10]),
  (12, true, [0, 1, 1, 2, 2, 0, 2, 0, 0, 0, 0, 0, 4]),
  (12, true, [0, 1, 3, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0]),
  (12, false, [0, 1, 7, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0]),
  (12, false, [0, 1, 1, 2, 6, 0, 2, 0, 0, 0, 0, 0, 0]),
  (12, false, [0, 1, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (13, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12]),
  (14, true, [0, 1, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6]),
  (14, false, [0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]),
  (15, true, [0, 1, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]),
  (16, true, [0, 1, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8]),
  (16, true, [0, 1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, true, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, true, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, true, [0, 1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 9, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 1, 0, 10, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 5, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 11, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (17, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16]),
  (18, true, [0, 1, 1, 2, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6]),
  (18, true, [0, 1, 1, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, false, [0, 1, 9, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, false, [0, 1, 3, 8, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, false, [0, 1, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18]),
  (20, true, [0, 1, 1, 0, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]),
  (20, true, [0, 1, 3, 0, 0, 4, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, false, [0, 1, 11, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, false, [0, 1, 1, 0, 10, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, false, [0, 1, 5, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (21, true, [0, 1, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12]),
  (21, false, [0, 1, 0, 14, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (22, true, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10]),
  (22, false, [0, 1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]

private def listedCode (i : Fin fixedCensus.length) : ℕ × Bool × List ℕ :=
  listedCodes[i.val]!

private def listedGroup (i : Fin fixedCensus.length) : CensusGroup :=
  (fixedCensus.get i).group

private theorem basicCode_matches (i : Fin fixedCensus.length) :
    ((listedGroup i).order, basicCode (listedGroup i)) = listedCode i := by
  change Fin 57 at i
  fin_cases i <;> decide +kernel

private theorem orders_found (i : Fin fixedCensus.length) :
    ∀ x, (boundedOrder (listedGroup i)
      (fun y => decide (y = (listedGroup i).identity)) x).isSome = true := by
  change Fin 57 at i
  fin_cases i <;> decide +kernel

private def allowedCollision (i j : ℕ) : Prop :=
  (i = 36 ∧ j = 38) ∨ (i = 39 ∧ j = 40)

private instance (i j : ℕ) : Decidable (allowedCollision i j) := by
  unfold allowedCollision
  infer_instance

private theorem locate_collision :
    ∀ i j : Fin fixedCensus.length, i < j → listedCode i = listedCode j →
      allowedCollision i.val j.val := by
  decide +kernel


private theorem no_equal_signatures_of_lt (i j : Fin fixedCensus.length) (hij : i < j)
    (horder : (listedGroup i).order = (listedGroup j).order)
    (hsig : (listedGroup i).EqualSignatures (listedGroup j)) : False := by
  have hcode : listedCode i = listedCode j := calc
    _ = ((listedGroup i).order, basicCode (listedGroup i)) := (basicCode_matches i).symm
    _ = ((listedGroup j).order, basicCode (listedGroup j)) :=
      Prod.ext horder (basicCode_agrees _ _ hsig horder (orders_found i) (orders_found j))
    _ = _ := basicCode_matches j
  have hcount := congrFun hsig.2.2.2.2.2 4
  rcases locate_collision i j hij hcode with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have hif : i = ⟨36, by decide⟩ := Fin.ext hi
    have hjf : j = ⟨38, by decide⟩ := Fin.ext hj
    rw [hif, hjf] at hcount
    change censusRow37.group.quotientOrderCounts 4 = censusRow39.group.quotientOrderCounts 4 at hcount
    rw [quotientRow37, quotientRow39] at hcount
    contradiction
  · have hif : i = ⟨39, by decide⟩ := Fin.ext hi
    have hjf : j = ⟨40, by decide⟩ := Fin.ext hj
    rw [hif, hjf] at hcount
    change censusRow40.group.quotientOrderCounts 4 = censusRow41.group.quotientOrderCounts 4 at hcount
    rw [quotientRow40, quotientRow41] at hcount
    contradiction


theorem wishpool_solution : wishpool_target_prop := by
  intro i j
  change (listedGroup i).order = (listedGroup j).order →
    (listedGroup i).EqualSignatures (listedGroup j) → i = j
  intro ho hs
  rcases lt_trichotomy i j with hij | heq | hji
  · exact (no_equal_signatures_of_lt i j hij ho hs).elim
  · exact heq
  · exact (no_equal_signatures_of_lt j i hji ho.symm
      ⟨hs.1.symm, hs.2.1.symm, hs.2.2.1.symm, hs.2.2.2.1.symm,
        hs.2.2.2.2.1.symm, hs.2.2.2.2.2.symm⟩).elim
