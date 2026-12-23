import TorusFiveEnvPossible
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

theorem m000_000 : Possible 0 0 0 0 :=
  build 0 0 0 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m001_000 : Possible 1 0 0 0 :=
  build 0 0 1 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m002_003 : Possible 2 0 0 3 :=
  build 0 0 2 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m003_000 : Possible 3 0 0 0 :=
  build 0 0 3 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m004_333 : Possible 4 3 3 3 :=
  build 0 0 4 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m005_003 : Possible 5 0 0 3 :=
  build 0 0 5 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m011_001 : Possible 11 0 0 1 :=
  build 0 1 1 0 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m012_023 : Possible 12 0 2 3 :=
  build 0 1 2 0 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m013_011 : Possible 13 0 1 1 :=
  build 0 1 3 0 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m015_023 : Possible 15 0 2 3 :=
  build 0 1 5 0 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m022_023 : Possible 22 0 2 3 :=
  build 0 2 2 0 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m023_223 : Possible 23 2 2 3 :=
  build 0 2 3 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m025_223 : Possible 25 2 2 3 :=
  build 0 2 5 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m033_111 : Possible 33 1 1 1 :=
  build 0 3 3 0 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m035_223 : Possible 35 2 2 3 :=
  build 0 3 5 0 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m055_223 : Possible 55 2 2 3 :=
  build 0 5 6 0 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m111_002 : Possible 111 0 0 2 :=
  build 1 1 1 0 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m111_111 : Possible 111 1 1 1 :=
  build 1 1 1 1 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m112_033 : Possible 112 0 3 3 :=
  build 1 1 2 0 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m112_223 : Possible 112 2 2 3 :=
  build 1 1 2 1 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m113_111 : Possible 113 1 1 1 :=
  build 1 1 3 1 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m115_133 : Possible 115 1 3 3 :=
  build 1 1 5 0 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m115_223 : Possible 115 2 2 3 :=
  build 1 1 5 1 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m122_233 : Possible 122 2 3 3 :=
  build 1 2 2 1 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m123_233 : Possible 123 2 3 3 :=
  build 1 2 3 0 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m125_233 : Possible 125 2 3 3 :=
  build 1 2 5 2 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m133_112 : Possible 133 1 1 2 :=
  build 1 3 3 0 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m135_233 : Possible 135 2 3 3 :=
  build 1 3 5 0 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m155_233 : Possible 155 2 3 3 :=
  build 1 5 5 2 2 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m222_333 : Possible 222 3 3 3 :=
  build 2 2 2 1 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m233_333 : Possible 233 3 3 3 :=
  build 2 3 3 2 0 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m333_112 : Possible 333 1 1 2 :=
  build 3 3 3 0 1 (by decide +kernel) (by decide) (by decide) (by decide)

theorem m335_333 : Possible 335 3 3 3 :=
  build 3 3 5 2 0 (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem realize {m x y z:ℕ} (X:x≤3) (Y:y≤3) (Z:z≤3)
    (E:lookup m x y z=true) : Possible m x y z:=by
  unfold lookup at E
  split at E
  · exact m000_000.grow E X Y Z
  · exact m001_000.grow E X Y Z
  · exact m002_003.grow E X Y Z
  · exact m003_000.grow E X Y Z
  · exact m004_333.grow E X Y Z
  · exact m005_003.grow E X Y Z
  · exact m011_001.grow E X Y Z
  · exact m012_023.grow E X Y Z
  · exact m013_011.grow E X Y Z
  · exact m015_023.grow E X Y Z
  · exact m022_023.grow E X Y Z
  · exact m023_223.grow E X Y Z
  · exact m025_223.grow E X Y Z
  · exact m033_111.grow E X Y Z
  · exact m035_223.grow E X Y Z
  · exact m055_223.grow E X Y Z
  · exact (Bool.or_eq_true _ _ |>.mp E).elim (fun h=>m111_002.grow h X Y Z)
      (fun h=>m111_111.grow h X Y Z)
  · exact (Bool.or_eq_true _ _ |>.mp E).elim (fun h=>m112_033.grow h X Y Z)
      (fun h=>m112_223.grow h X Y Z)
  · exact m113_111.grow E X Y Z
  · exact (Bool.or_eq_true _ _ |>.mp E).elim (fun h=>m115_133.grow h X Y Z)
      (fun h=>m115_223.grow h X Y Z)
  · exact m122_233.grow E X Y Z
  · exact m123_233.grow E X Y Z
  · exact m125_233.grow E X Y Z
  · exact m133_112.grow E X Y Z
  · exact m135_233.grow E X Y Z
  · exact m155_233.grow E X Y Z
  · exact m222_333.grow E X Y Z
  · exact m233_333.grow E X Y Z
  · exact m333_112.grow E X Y Z
  · exact m335_333.grow E X Y Z
  · contradiction

theorem sharp {m x y z:ℕ} (xy:x≤y) (yz:y≤z) (Z:z≤3):
    Possible m x y z ↔ lookup m x y z=true:=by
  refine ⟨?_,realize (by omega) (by omega) Z⟩
  rintro ⟨M,a,b,c,rfl,A,B,D,E⟩
  have H:=required E A B D
  rw [b0,b1,b2,fits,show low3 x y z=x by unfold low3;omega,
    show mid3 x y z=y by unfold mid3 low3 high3;omega,show high3 x y z=z by unfold high3;omega] at H
  exact H

#print axioms sharp

end Torus.Pencil.Fuse.Envelope
