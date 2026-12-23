import TorusFiveArborOrbitRayDuskIndex
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

open Fill (Shade Sync)
variable {d:ℕ} {u:Shade d}

theorem gap_avoid (H:u∈gaps d) (i:Fin (d+1)):u≠value d i:=by
  intro E
  exact mem_compl.mp H (mem_image.mpr ⟨i,mem_univ _,E.symm⟩)

theorem gap_far (P:0<d) (H:u∈gaps d):¬u.val≡0 [MOD 2^(d-1)]:=by
  intro E
  have B:u.val<2^(d-1)*2:=by
    rw [←pow_succ,Nat.sub_add_cancel P]
    exact u.isLt
  have T:u.val%2^(d-1)=0:=by simpa [Nat.ModEq] using E
  rcases Trio.halves B with L|L
  · exact gap_avoid H 0 (by rw [origin];exact Fin.ext (by simp [L.trans T]))
  apply gap_avoid H (Fin.last d)
  apply Fin.ext
  change u.val=(top d).val
  rw [top_val P]
  rw [T,zero_add] at L
  exact L

theorem gap_split (P:0<d) (H:u∈gaps d):
    ¬Sync u (top d) 0 ∧ ¬Sync u 0 (top d):=by
  have V:(top d).val≡0 [MOD 2^(d-1)]:=by
    rw [top_val P]
    exact dvd_rfl.modEq_zero_nat
  let i:Fin (d+1):=⟨d-1,by omega⟩
  exact ⟨fun B=>gap_far P H ((B i).mpr V),
    fun B=>gap_far P H (((B i).mpr V.symm).trans V)⟩

end
end Torus.Duplex.Dusk
