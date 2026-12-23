import TorusFiveTwelveGraphs
namespace Torus.Twelve
variable (B : Board)

theorem lift2 (v w : ℤ) (h : (4:ℤ) ∣ v-w) :
    ((v/2:ℤ):H) = ↑(w/2) ∨ ((v/2:ℤ):H)=↑(w/2)+2 := by
  have t : (v/2)%4 = (w/2)%4 ∨ (v/2)%4 = (w/2+2)%4 := by omega
  rcases t with e|e
  · exact .inl ((ZMod.intCast_eq_intCast_iff _ _ 4).mpr e)
  right
  have z := (ZMod.intCast_eq_intCast_iff (v/2) (w/2+2) 4).mpr e
  simpa only [Int.cast_add,Int.cast_ofNat] using z

theorem Board.graph (r : K) (s : Par) : Nonempty (Graph B r s) := by
  obtain ⟨f,_,rr,h⟩ := B.section4 r
  obtain ⟨u,hu⟩ := has_parity h s
  have two (x : ℤ) : ∃ a b : Fin 8, B.X (f a) = ↑x ∧ B.X (f b) = ↑(x+2) ∧
      B.par (f a) = s ∧ B.par (f b) = s ∧
      (B.Y (f b) = B.Y (f a) ∨ B.Y (f b) = B.Y (f a)+2) := by
    obtain ⟨a,ax,ay⟩ := Shear.match_row (a:=2) Nat.prime_two h u x (j:=0)
      (by decide) (by simp)
    change (4:ℤ) ∣ (B.f (f a)).1-x at ax
    change (2:ℤ) ∣ (B.f (f a)).2-(B.f (f u)).2 at ay
    obtain ⟨b,bx,by'⟩ := Shear.match_row (a:=2) Nat.prime_two h a (x+2) (j:=1)
      (by decide) (by change (2:ℤ) ∣ (B.f (f a)).1-(x+2); omega)
    change (4:ℤ) ∣ (B.f (f b)).1-(x+2) at bx
    change (4:ℤ) ∣ (B.f (f b)).2-(B.f (f a)).2 at by'
    have ea : B.par (f a) = s := ((ZMod.intCast_eq_intCast_iff _ _ 2).mpr
      (Int.modEq_iff_dvd.mpr ay)).symm.trans hu
    exact ⟨a,b,((ZMod.intCast_eq_intCast_iff _ _ 4).mpr (Int.modEq_iff_dvd.mpr ax)).symm,
      ((ZMod.intCast_eq_intCast_iff _ _ 4).mpr (Int.modEq_iff_dvd.mpr bx)).symm,
      ea,((ZMod.intCast_eq_intCast_iff _ _ 2).mpr (Int.modEq_iff_dvd.mpr
        ((by decide : (2:ℤ) ∣ 4).trans by'))).symm.trans ea,lift2 _ _ by'⟩
  obtain ⟨a,c,xa,xc,pa,pc,e⟩ := two 0
  obtain ⟨b,d,xb,xd,pb,pd,o⟩ := two 1
  let g (x : H) := if x=0 then a else if x=1 then b else if x=2 then c else d
  apply graph_of_four B r s (fun x => f (g x)) (fun _ => rr _)
  · intro x
    unfold g
    split_ifs <;> assumption
  · intro x
    rcases (by decide : ∀ x : H, x=0 ∨ x=1 ∨ x=2 ∨ x=3) x with rfl|rfl|rfl|rfl
    · exact xa
    · exact xb
    · exact xc
    exact xd
  · exact e
  exact o

theorem Board.monochrome_pair {a : K} (A : Graph B a 0) (D : Graph B a 1) :
    (∃ z, ∀ x, B.z (A.idx x) = z) ∨ (∃ z, ∀ x, B.z (D.idx x) = z) := by
  have ne (x y) : B.z (A.idx x) ≠ B.z (D.idx y) :=
    B.cross ((A.row x).trans (D.row y).symm) (by rw [A.par,D.par];decide)
  by_cases ha : ∀ x, B.z (A.idx x) = B.z (A.idx 0)
  · exact Or.inl ⟨_,ha⟩
  push Not at ha
  obtain ⟨x,hx⟩ := ha
  have arg : ∀ a b c d : K, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c = d := by decide
  exact .inr ⟨B.z (D.idx 0),fun y => arg _ _ _ _ hx (ne x y) (ne 0 y) (ne x 0) (ne 0 0)⟩

#print axioms Board.graph
#print axioms Board.monochrome_pair
end Torus.Twelve
