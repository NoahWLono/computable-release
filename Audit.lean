import Release

/-! Kernel-check the examples and display the foundations of the principal theorems. -/
open Release

private def onlyOnZero : Adaptive.Experiment Unit 2 :=
  ⟨fun _ => true, fun c _ => if c = 0 then some () else none, 1⟩

example : Adaptive.grantCount onlyOnZero = 1 := by decide
example : Adaptive.wins onlyOnZero 1 3 (Adaptive.readChallenge 3) = 5 := by decide
example : Split.combine (Split.encrypt (65 : BitVec 8) (19, 27)) (some 19) none = none := rfl
example : Split.combine (Split.encrypt (65 : BitVec 8) (19, 27)) (some 19) (some 27) = some 65 := rfl
example : Offline.supportsOverlap (fun _ => 3) (fun b _ i => if b then i + 2 else i) .zero =
    true := by decide
example : Offline.supportsOverlap (fun _ => 3) (fun b _ i => if b then i + 3 else i) .zero =
    false := by decide

#print axioms Release.envelope_correct
#print axioms Release.exists_certificate_iff
#print axioms Release.public_event_count
#print axioms Release.Adaptive.wins_le
#print axioms Release.Adaptive.wins_attained
#print axioms Release.Split.certificate_open
#print axioms Release.Split.one_share_count
#print axioms Release.accepts_primrec
#print axioms Release.eventuallyReleases_iff_dom
#print axioms Release.no_eventual_classifier
#print axioms Release.no_negative_recognizer
#print axioms Release.misses_computable_cutoff
#print axioms Release.Portfolio.score_le
#print axioms Release.Portfolio.score_optimal
#print axioms Release.Portfolio.optimum_formula
#print axioms Release.Portfolio.finiteWins_le_eventual
#print axioms Release.Portfolio.stabilizes
#print axioms Release.Portfolio.no_eighth_estimator
#print axioms Release.Portfolio.midpoint_sharp
#print axioms Release.Offline.no_offline_scheme
