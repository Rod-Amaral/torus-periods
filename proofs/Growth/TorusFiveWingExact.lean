import TorusFiveWingAll
import TorusFiveWingOrient
import TorusFivePeakFour
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Torus.Square Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem excluded {m n:ℕ} (H:Feasible 3 4 9 z) (E:SameBase (trim z) p)
    (Q:layout (scene (design (trim z) p) u) m n) (W:disconnected m n)
    (A:0<m) (B:0<n) (X:m≤9) (Y:n≤9):False:=by
  obtain ⟨i,U,V,D⟩:=Q
  apply W.deny X Y (i:=i) (actual H E u)
  · rw [←U]
    exact chart_for H E i u (by rw [U];omega)
  · rw [←V]
    exact chart_for H E (i+1) u (by rw [V];omega)
  rw [←D]
  exact chart_for H E (i-1) u (by rw [D];omega)

theorem impossible (H:Feasible 3 4 9 z):False:=by
  obtain ⟨p,L⟩:=first_two H
  have E:SameBase (trim z) p:=fun h i=>
    nine fun j k=>(reduction z _ (by decide:2≤8)).trans (L h i (put j k.val))
  obtain ⟨u,T⟩:=location H E
  rcases T with Q|Q|Q|Q|Q
  · exact excluded H E Q join11 (by decide) (by decide) (by decide) (by decide)
  · exact excluded H E Q join62 (by decide) (by decide) (by decide) (by decide)
  · exact excluded H E Q join37 (by decide) (by decide) (by decide) (by decide)
  · exact excluded H E Q join84 (by decide) (by decide) (by decide) (by decide)
  exact excluded H E Q join95 (by decide) (by decide) (by decide) (by decide)

theorem tenth : heightIndex 3 4=10:=by
  have b : heightIndex 3 2=5 := by
    rw [heightIndex,formula_odd_square 3 (prime 3) (by decide), (prime 3).factorization_pow]
    simp
  have g : heightIndex 3 4 ≤ heightIndex 3 2+5:=
    two_step (p:=3) (a:=2) (by decide) (by decide) (by decide)
  have lower:¬heightIndex 3 4≤9:=by
    intro W
    obtain ⟨z,H⟩:=(feasible_iff (p:=3) (by decide:0<4) (by decide:4≤9)).mpr W
    exact impossible H
  omega

theorem formula81 : exactFormula 81=59049:=by
  rw [show 81=(3:ℕ)^4 by decide,power_index (prime 3) (by decide : 0<4),tenth]
  decide

theorem width81 :
    IsLeast {M | SetPeriod 81 M} 59049 ∧ ∀ M, SetPeriod 81 M → 59049 ∣ M := by
  rw [←formula81]
  exact all_widths 81 (by decide)

#print axioms impossible
#print axioms tenth
#print axioms formula81
#print axioms width81

end Torus.Pencil.Fuse.Wing
