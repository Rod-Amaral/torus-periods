import TorusFiveArborOrbitRayShare

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

variable {m:ℤ} {V:Finset I}

open Ovals

theorem Panel.labels [Fintype I] (H:Panel q p d V f m)
    (h:Grid q p k d f) (ho:2<q) (lt:∀r,¬heavy q p d V f m r):
    Labels q (q^k) (p+1-shade q d):=by
  obtain ⟨T,large,hs⟩:=H.shared ho lt
  apply Labels.mono (t:=T.card) _ (by omega)
  apply all_common (Tree.prime p) h.co f h.cap T rfl
  intro z hz i
  obtain ⟨l,hl,e⟩:=mem_image.mp (hs (i.val:Q) hz)
  refine ⟨l,?_,e⟩
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (mem_part.mp hl).2

theorem panels_alternative [Fintype I] (h:Grid q p k d f) (ho:2<q):
    Labels q (q^k) (p+1-shade q d) ∨ ∃r,heavy q p d univ f 1 r:=by
  by_cases e:∃r,heavy q p d univ f 1 r
  · exact Or.inr e
  push Not at e
  exact Or.inl ((panel_top h).labels h ho e)

theorem panels_jump [Fintype I] (h:Grid q p k d f) (ho:2<q) (range:Linear.Range q p)
    (gap:q^(Nat.clog q (p+1)-1)+shade q d<p+1):
    tau (q*p) (q^k*p)=q*(p+1) ∨ ∃r,heavy q p d univ f 1 r:=by
  rcases panels_alternative h ho with L|E
  · left
    have hq:=Tree.prime q
    have u:=Nat.pow_pos hq.pos (n:=Nat.clog q (p+1)-1)
    have z:=(Tall.label_capacity (a:=1) (k:=k) (t:=p+1-shade q d) hq
      (by decide) (by omega)).mp (by rwa [pow_one])
    have g:Nat.clog q (p+1)≤Nat.clog q (p+1-shade q d):=by
      by_contra! e
      have :=(Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1-shade q d)
        (y:=Nat.clog q (p+1)-1)).mp (by omega)
      omega
    have e:=(Linear.sharp (a:=1) hq (by decide) (Tree.prime p) range k).mpr
      ((Nat.add_le_add_left (Nat.sub_le_sub_right g 1) _).trans z)
    simpa only [pow_one] using e
  exact Or.inr E

end
end Torus.OrbitRay
