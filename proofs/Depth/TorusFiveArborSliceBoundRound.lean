import TorusFiveArborSliceBoundApplication
namespace Torus.Pencil.Arbor.Depth.SliceBound
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.Density
variable {c t₀:ℤ}

theorem multiples (T:Settled p (a+b) b f A):p^a∣groupSize p (a+b) f A:=by
  induction b generalizing f with
  | zero=>
    simp only [Nat.add_zero] at *
    by_cases V:0<groupSize p a f A
    · obtain ⟨x,X⟩:=card_pos.mp V
      obtain ⟨X,E⟩:=mem_filter.mp X
      have L:Solid p a f A:=fun y Y=>T _ (mem_range.mp X) _ Y (by simp) E
      unfold groupSize
      rw [filter_true_of_mem (fun i I=>L i (mem_range.mp I)),card_range]
    rw [Nat.eq_zero_of_not_pos V];exact dvd_zero _
  | succ b ih=>
    rw [←Nat.add_assoc,count]
    exact Finset.dvd_sum (fun j _=>ih (T.down j))

theorem chunk (H:Feasible p (a+d) n z) (L:Active (root p z)) (D:0<d) (ρ:F) (c:ℤ):
    p^a∣hits p (a+d) d z ρ c:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero D.ne'
  have V:DecidedBy p (a+(d+1)) (d+1) (d+2) z:=starts (a:=a+d) H L d
  have K:Settled p (a+(d+1)) (d+1) (mark z (d+1) ρ c) 0:=by
    intro x X y Y W C
    apply marked.mpr
    apply (Int.modEq_iff_dvd.mpr (V x X y Y W)).symm.trans
    apply (marked.mp C).trans
    rw [Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub,pow_succ _ (d+1)]
    obtain ⟨u,U⟩:=((dvd_pow_self _ (Nat.succ_ne_zero d)).trans W)
    exact ⟨(ρ.val:ℤ)*u,by rw [U];ring⟩
  simpa only [hits,groupSize,marked] using multiples K

end Torus.Pencil.Arbor.Depth.SliceBound
