import TorusFiveArborBoxRules
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

theorem splice (hp:p.Prime) (a b:Rule e p) (t:ℕ):
    ∃d:Rule e p,∀y:ℤ,d.val y=if (y:ZMod p).val=t then b.val y else a.val y:=by
  refine ⟨⟨fun y=>if (y:ZMod p).val=t then b.val y else a.val y,?_⟩,fun _=>rfl⟩
  intro l D x y E
  obtain ⟨j,J,rfl⟩:=(Nat.dvd_prime_pow hp).mp D
  by_cases Z:j=0
  · simp [Z,Int.modEq_iff_dvd]
  have F:(x:ZMod p)=(y:ZMod p):=(ZMod.intCast_eq_intCast_iff ..).mpr
    (E.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_pow_self _ Z)))
  dsimp only
  rw [F]
  split
  · exact b.2 _ D _ _ E
  exact a.2 _ D _ _ E

theorem member_update (g:∀p,Rule e p) {a b:Rule e p} (E:a.val (f i).2=b.val (f i).2):
    i∈hitsAll S e f V (update g p a) ↔ i∈hitsAll S e f V (update g p b):=by
  rw [hitsAll,hitsAll,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  by_cases ne:q=p
  · subst q
    simp [E]
  simp [ne]

theorem atlas (D:∀p∈S,Nat.Prime p) (N:0<m) (A:m=∏p∈S,p^e p)
    (H:AffineTest m k f V) (J:∀p∈S,Columnar m f V (label f p)):
    Atlas S (hitsAll S e f V) (label f):=by
  subst m
  have K (g:∀p,Rule e p):(hitsAll S e f V g).card=k:=by
    obtain ⟨u,U,E⟩:=hitsAll_eq D e V f g
    rw [←E,H.every N U]
  constructor
  · exact fun g h=>(K g).trans (K h).symm
  · intro p P g
    obtain ⟨u,U,E⟩:=hitsAll_eq D e V f g
    rw [←E]
    exact (J p P).every N U
  intro p P a b t
  obtain ⟨d,E⟩:=splice (D p P) a b t
  refine ⟨d,?_⟩
  intro g i
  unfold label
  split
  · exact member_update g ((E _).trans (ite_eq_left (by assumption)))
  exact member_update g ((E _).trans (ite_eq_right (by assumption)))

#print axioms atlas

end Box

end Torus.Projection
