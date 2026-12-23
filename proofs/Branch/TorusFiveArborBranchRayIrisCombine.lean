import TorusFiveArborBranchRayIrisTransfer
namespace Torus.Pencil.Arbor.Depth.BranchRay.Iris
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Tide
open Torus.Pencil.Arbor.Depth.BranchRay.Wake
variable {a b d n t k j x y q w v u c e h m:ℕ} {U V:Finset ℕ}
local notation "F" => ZMod 3
variable {z:ℕ→ℤ} {f:ℕ→F}
variable {i l r o s:F} {M:F→F→ℤ} {E:F→ℕ} {N:F→ℤ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem triple (G:Frame M t E) (R:0<E r) (S:0<E s) (O:0<E o)
    (I:r≠s) (J:r≠o) (K:s≠o) (i:F):rowSum M i=3*line M r 0 i:=by
  have P:=Iris.balance (G.flat s S) (G.flat o O) K I.symm J.symm i 0
  rw [G.flat r R 0] at P
  linarith

theorem order (E:F→ℕ):∃r s o:F,r≠s ∧ r≠o ∧ s≠o ∧ E s≤E r ∧ E o≤E s:=by
  obtain ⟨r,_,W⟩:=exists_max_image (univ:Finset F) E univ_nonempty
  have D:r≠r+1 ∧ r≠r-1 ∧ r+1≠r-1:=(show ∀r:F,r≠r+1 ∧ r≠r-1 ∧ r+1≠r-1 by decide) r
  rcases le_total (E (r-1)) (E (r+1)) with K|K
  · exact ⟨r,r+1,r-1,D.1,D.2.1,D.2.2,W _ (mem_univ _),K⟩
  exact ⟨r,r-1,r+1,D.2.1,D.1,D.2.2.symm,W _ (mem_univ _),K⟩

theorem combine (G:Frame M t E):Law (t+1) (∑w:F,E w) (rowSum M):=by
  obtain ⟨r,s,o,I,J,K,D,Y⟩:=Iris.order E
  rw [three _ I J K]
  refine ⟨?_,?_,?_⟩
  · have :=(G.law r 0).size
    rw [pow_succ _ (t+1)]
    omega
  · intro a A i l
    cases a with
    | zero=>simp
    | succ a=>
      rw [pow_succ] at A
      by_cases W:0<E s
      · have P:3^a<E r:=by omega
        by_cases Z:0<E o
        · have V:=triple G (r:=r) (by omega) W Z I J K
          rw [V i,V l,←mul_sub,pow_succ']
          exact mul_dvd_mul_left _ ((G.law r 0).congr a P i l)
        exact congr_two G P W I J K (by omega) i l
      exact congr_one G (s:=r) (by rw [pow_succ];omega) i l
  intro a A i
  cases a with
  | zero=>simp
  | succ a=>
    rw [pow_succ] at A
    by_cases W:0<E s
    · by_cases Z:0<E o
      · have V:=triple G (r:=r) (by omega) W Z I J K
        rw [V i,pow_succ']
        exact mul_dvd_mul_left _ ((G.law r 0).each a (by omega) i)
      exact each_two G (by rw [pow_succ];omega) W I i
    exact each_one G (s:=r) (by rw [pow_succ];omega) i

theorem empty (N:F→ℤ) (t:ℕ):Law t 0 N:=
  ⟨Nat.zero_le _,fun _ P=>False.elim ((Nat.not_lt_zero _) P),
    fun _ P=>False.elim ((Nat.not_lt_zero _) P)⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Iris
