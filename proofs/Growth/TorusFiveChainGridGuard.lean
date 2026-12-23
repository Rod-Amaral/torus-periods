import TorusFiveChainGridPrice
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable (B:Board) {i j k:I23} {small:Bool} {pair w:ℕ}

def Board.Stage (small:Bool) : Prop :=
  (small=true→9≤(B.band 1).card) ∧ (small=false→15≤B.size)

def Board.Go (i:I23) (pair:ℕ) : Prop :=
  B.y i%2=0 ∧ (pair=0 ∨ (pair=harsh ∧ 9≤(B.band 1).card) ∨
    (pair=soft ∧ 7≤(B.band 1).card ∧ 3≤(B.next i).card))

theorem Board.bar_first (h:B.Go i pair) (ne:i≠k) :
    (tile pair >>> (2064-B.key i)).testBit (B.key k)=false:=by
  rw [Nat.testBit_shiftRight]
  have F:=B.event i k
  rcases h with ⟨yi,h|⟨h,n⟩|⟨h,n,g⟩⟩
  · simp [h,tile]
  · subst pair
    by_contra e; simp only [Bool.not_eq_false] at e
    have d:=F.1 e
    obtain ⟨a,b,c⟩:=B.gaps i k
    have p : B.y k%2=0:=by
      by_contra e
      have u: ∀x y:Fin 16, y.val%2=1→weight x y<8:=by decide +kernel
      rw [B.wt] at d
      have t:=u ⟨((B.x k-B.x i)%16).toNat,by omega⟩ ⟨((B.y k-B.y i)%16).toNat,by omega⟩
      dsimp only at t
      omega
    have:=B.single ne (p.trans yi.symm) 1 (by omega)
    omega
  · subst pair
    by_contra e; simp only [Bool.not_eq_false] at e
    obtain ⟨_,q,s⟩:=F.2.1 e
    have:=B.neighbor_pair yi q.symm ne
    omega

theorem Board.block (stage:B.Stage small) (a:B.y i%2=0) (b:B.y j%2=0)
    (share:small=true→B.x j%4=B.x i%4→B.y j%4=B.y i%4)
    (ij:i≠j) (ik:i≠k) (jk:j≠k) (p:w.testBit (B.key k)=false) :
    (addBars small (B.key i) (B.key j) w).testBit (B.key k)=false:=by
  have E:=B.gaps i j
  let d:=gap (B.key i) (B.key j)
  let e:=gap (B.key i) (B.key k)
  have f:d/32%2=0:=by unfold d;omega
  have line:(tile (transmit d)).testBit e=false:=by
    have o:transmit d=fan d:=decode ⟨d,E.1⟩ f
    rw [o]
    by_contra t; simp only [Bool.not_eq_false] at t
    exact B.ok i j k ij ik jk (fan_line t)
  let extra:= if small && decide (d%4=0) then
    (if d/128%2=0 then narrow else broad) else 0
  have plus:(tile extra).testBit e=false:=by
    dsimp only [extra]
    split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have low:=stage.1 h.1
      have u:B.x j%4=B.x i%4:=by unfold d at h;omega
      have F:=B.event i k
      split
      · rename_i ht
        by_contra hit; simp only [Bool.not_eq_false] at hit
        obtain ⟨x,y⟩:=F.2.2.2 hit
        unfold d at ht
        have g:=share h.1 u
        have z:B.y k%4=B.y i%4:=by
          have m:∀t:Fin 4096,(tile narrow).testBit t=true→t.val/32%4=0:=by
            intro t hh
            have :=(marks t).2.2.2 hh
            omega
          obtain ⟨l,_,q⟩:=B.gaps i k
          have t:=m ⟨_,l⟩ hit
          dsimp only at t
          omega
        have r:=B.costly low a b (by omega) ij ik jk u x.symm g z
        omega
      rename_i ht
      by_contra hit; simp only [Bool.not_eq_false] at hit
      obtain ⟨x,y⟩:=F.2.2.1 hit
      unfold d at ht
      have g:=share h.1 u
      have r:=B.costly low a b (by omega) ij ik jk u x.symm g y.symm
      omega
    simp [tile]
  rw [addBars,Nat.testBit_or,p,Bool.false_or,Nat.testBit_shiftRight]
  change (tile (transmit d ||| extra)).testBit e=false
  have O:∀u v:ℕ,tile (u ||| v)=tile u ||| tile v:=by
    intro u v
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp only [Bool.and_or_distrib_left, Bool.or_assoc, Bool.or_left_comm]
  rw [O,Nat.testBit_or,line,plus];rfl

end

end Torus.Chain
