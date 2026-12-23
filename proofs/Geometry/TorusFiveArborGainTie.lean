import TorusFiveArborGainBase
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

def peak (a d:ℕ) (r:T) (z:ℕ→ℤ) (x:ℕ):=
  load a d r z x+gap a d r z x

theorem upper (hx:x<3^a) (D:(3:ℤ)^d∣z x-z y) (r:T):
    peak a d r z x≤peak a d r z y:=by
  have B:=le_gap hx D r
  have E:gap a d r z x≤peak a d r z y-load a d r z x:=by
    apply gap_le
    intro w hw W
    have V:=(le_gap hw (show (3:ℤ)^d∣z w-z y by
      rw [←sub_add_sub_cancel (z w) (z x) (z y)]
      exact dvd_add W D) r)
    unfold peak
    omega
  unfold peak at *
  omega

theorem peak_eq (hx:x<3^a) (hy:y<3^a) (D:(3:ℤ)^d∣z x-z y) (r:T):
    peak a d r z x=peak a d r z y:=
  le_antisymm (upper hx D r) (upper hy (dvd_sub_comm.mp D) r)

theorem peak_le (H:Feasible 3 (a+1) n z) (hx:x<3^(a+1)) (d:ℕ) (N:r≠0):
    peak (a+1) d r z x≤3^a:=by
  have E:gap (a+1) d r z x≤3^a-load (a+1) d r z x:=by
    apply gap_le
    intro y hy _
    have:=load_any (d:=d) H.free hy N
    omega
  have:=load_any (d:=d) H.free hx N
  unfold peak
  omega

theorem Narrow.tie (H:Narrow b z) (hx:x<3^2) (F:5≤waste 3 2 b (child z i) x)
    (N:r≠0):
    peak 3 2 r z (put i x)=cross 2 2 r z i x+3*peak 2 2 r (child z i) x:=by
  have L:2≤b:=(H.row i).deep
  have V:(2,r)∈Allowed 3 (b+1):=allowed_iff.mpr ⟨by omega,.inl N⟩
  have U:=H.bound _ (put_lt i hx)
  rw [waste,←sum_erase_add _ _ V] at U F
  have S:3*(∑ w ∈ (Allowed 3 (b+1)).erase (2,r),gap 2 w.1 w.2 (child z i) x) ≤
      ∑ w ∈ (Allowed 3 (b+1)).erase (2,r),gap 3 w.1 w.2 z (put i x):=by
    rw [mul_sum]
    exact sum_le_sum (fun w _=>gap_branch H.good.lip i 2 w.1 x w.2)
  have G:3*gap 2 2 r (child z i) x≤gap 3 2 r z (put i x):=gap_branch H.good.lip i 2 2 x r
  dsimp only at U F
  rw [peak,peak,load_step H.good.lip]
  omega

theorem Narrow.two (H:Narrow b z):Prefix 3 3 2 z:=by
  intro x hx y hy
  obtain ⟨i,u,U,rfl⟩:=breakdown hx
  obtain ⟨l,v,V,rfl⟩:=breakdown hy
  have B (s:T):Prefix 3 2 1 (child z s):=fixed_low (H.row s).good.lip (H.row s).flat 1
  have E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^2]:=by
    by_cases li:l=i
    · rw [li]
    exact H.good.live_next (H.row i).live (by decide:0<1) (B i) (B l) li
      (Int.modEq_iff_dvd.mpr (fixed_low H.good.lip H.flat 2 _ (put_lt i (by decide:0<3^2))
        _ (put_lt l (by decide:0<3^2))))
  exact Int.modEq_iff_dvd.mp (((B i).mod_put H.good.lip U (by decide)).trans
    (E.trans ((B l).mod_put H.good.lip V (by decide)).symm))

#print axioms Narrow.tie
#print axioms Narrow.two

end Torus.Pencil.Trio.Gain
