import TorusFiveArborPlateHigh
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

open Torus.Compression.SectionLine
variable {d:Option (ZMod 3)} {r:ZMod 3} {L:ℕ}

theorem Peak.separate (P:Peak E f i) (J:j∈box E f i) (N:j≠i) (A:Along f 9 i j):False:=by
  have K:j∈(box E f i).erase i:=mem_erase.mpr ⟨N,J⟩
  have U:=demand P.cap P.inside (singleton_subset_iff.mpr K) (by simp [A])
  have V:=load_needed P.inside (singleton_subset_iff.mpr K) (by simp [A])
  rw [card_singleton] at U V
  have H:=P.size
  have B:(box E f i).card≤5:=by omega
  obtain ⟨d,D⟩:=A.nine
  have G:=toll_le K d
  have W:=P.allow d
  have L (e:Option (ZMod 3)):5*loadInside E f i e+9*crossCount E f i e≤63:=by
    by_cases Q:5≤crossCount E f i e
    · have:=P.zero Q
      have:=P.seven B e
      omega
    have:=P.allow e
    omega
  have F:=three_other d L
  rw [sum_add_distrib,←mul_sum,←mul_sum] at F
  have R:=rooms E f i
  have T:=three_other d P.bound
  omega

theorem Peak.unique (P:Peak E f i) (J:j∈box E f i) (K:w∈box E f i)
    (Q:Along f 9 j w):j=w:=by
  by_contra N
  exact (P.switch J).separate (by rw [same_box (mem_box.mp J).2];exact K) (Ne.symm N) Q

theorem Peak.localPair (P:Peak E f i) (J:j∈box E f i) (K:w∈box E f i) (N:j≠w)
    (R:residue (tag f d) j=residue (tag f d) w):LocalPair (first f d) (tag f d) j w:=by
  obtain ⟨A,B⟩:=(level_one d).mp ((mem_box.mp J).2.rev.join (mem_box.mp K).2)
  exact ⟨A,R,fun V=>N (P.unique J K ((level_two d).mpr ⟨V,(tag_eq B).mp R⟩))⟩

theorem Peak.three (P:Peak E f i):(box E f i).card=3:=by
  obtain ⟨d,D⟩:=P.high
  have Q:Set.InjOn (residue (tag f d)) (box E f i):=by
    intro x X y Y V
    by_contra N
    have:=P.low X Y (P.localPair X Y N V)
    omega
  have B:=card_le_univ ((box E f i).image (residue (tag f d)))
  rw [card_image_of_injOn Q,ZMod.card] at B
  exact le_antisymm B P.bounds.1

theorem Peak.six (P:Peak E f i) (d:Option (ZMod 3)):crossCount E f i d≤6:=by
  have:=P.bound d
  rw [P.three] at this
  exact this

theorem Peak.positive (P:Peak E f i) (d:Option (ZMod 3)):0<crossCount E f i d:=by
  have R:=rooms E f i
  rw [P.three] at R
  have:=P.size
  have:=three_other d P.six
  omega

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
