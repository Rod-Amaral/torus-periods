import TorusFiveChainGridBits
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

def foldRows (w:ℕ):=combineBits (combineBits (combineBits (combineBits (w >>> 32) 1024) 512) 256) 128

theorem fold_hit {w x y:ℕ} (a:w.testBit (ix x y)=true) (p:y<64) (q:y%2=1) :
    (foldRows w).testBit (x+64*(y/2%2))=true:=by
  have E:∀j:ℕ, j<16→w.testBit (x+64*(y/2%2)+32+128*j)=true→
      (foldRows w).testBit (x+64*(y/2%2))=true:=by
    intro j hj e
    simp only [foldRows,combineBits,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    interval_cases j
    · exact .inl (.inl (.inl (.inl (by convert e using 2;omega))))
    · exact .inr (.inl (.inl (.inl (by convert e using 2;omega))))
    · exact .inl (.inr (.inl (.inl (by convert e using 2;omega))))
    · exact .inr (.inr (.inl (.inl (by convert e using 2;omega))))
    · exact .inl (.inl (.inr (.inl (by convert e using 2;omega))))
    · exact .inr (.inl (.inr (.inl (by convert e using 2;omega))))
    · exact .inl (.inr (.inr (.inl (by convert e using 2;omega))))
    · exact .inr (.inr (.inr (.inl (by convert e using 2;omega))))
    · exact .inl (.inl (.inl (.inr (by convert e using 2;omega))))
    · exact .inr (.inl (.inl (.inr (by convert e using 2;omega))))
    · exact .inl (.inr (.inl (.inr (by convert e using 2;omega))))
    · exact .inr (.inr (.inl (.inr (by convert e using 2;omega))))
    · exact .inl (.inl (.inr (.inr (by convert e using 2;omega))))
    · exact .inr (.inl (.inr (.inr (by convert e using 2;omega))))
    · exact .inl (.inr (.inr (.inr (by convert e using 2;omega))))
    · exact .inr (.inr (.inr (.inr (by convert e using 2;omega))))
  apply E (y/4) (by omega)
  convert a using 2
  unfold ix;omega

variable (B:Board) {i j:I23} {r:ℤ} {w:ℕ}

theorem Board.odd_unique (h:15≤B.size) (a:i∈B.zone 1 r) (b:j∈B.zone 1 r) (ne:i≠j) :
    B.x j%16≠B.x i%16 ∧ B.y j%4=B.y i%4:=by
  rw [B.zone_mem] at a b
  have t:=B.single ne (b.1.trans a.1.symm) 0 (by omega)
  unfold size at h
  exact (B.rules i j).2.2.2.1 (by omega) (by omega) (by omega)

theorem Board.fold_card (h:15≤B.size) (each:∀i∈B.band 1,w.testBit (B.key i)=true)
    (r:ℤ) :
    (B.zone 1 r).card≤rankBits (foldRows w >>> r.toNat):=by
  by_cases n:(B.zone 1 r).Nonempty
  · obtain ⟨i,hi⟩:=n
    let d:=((B.y i%64).toNat/2%2)
    let u:=foldRows w >>> r.toNat
    let f (j:I23):=(B.x j%16).toNat/2
    have card:(B.zone 1 r).card≤(lit (u >>> (64*d))).card:=by
      refine card_le_card_of_injOn f ?_ ?_
      · intro j hj
        have g:B.y j%4=B.y i%4:=by
          by_cases e:i=j
          · rw [e]
          exact (B.odd_unique h hi hj e).2
        have c:=(B.zone_mem _ _ _).mp hj
        have v:=each j ((B.band_mem 1 j).mpr c.1)
        have q:=(fold_hit (w:=w) (x:=(B.x j%16).toNat) (y:=(B.y j%64).toNat) v
          (by omega) (by omega))
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (by unfold f;omega),?_⟩
        rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
        convert q using 2
        unfold f d;omega
      intro j hj k hk e
      by_contra ne
      have g:=B.odd_unique h hj hk ne
      simp only [mem_coe,B.zone_mem] at hj hk
      unfold f at e
      omega
    rw [←compact_eq] at card
    have z:d=0∨d=1:=by unfold d;omega
    rcases z with z|z
    · rw [z,mul_zero,Nat.shiftRight_zero] at card
      exact card.trans (le_max_left _ _)
    rw [z,mul_one] at card
    exact card.trans (le_max_right _ _)
  simp [not_nonempty_iff_eq_empty.mp n]

theorem Board.available (h:15≤B.size) (each:∀i∈B.band 1,w.testBit (B.key i)=true) :
    7≤slots w:=by
  have l:=B.fold_card h each 0
  have r:=B.fold_card h each 1
  have t:=B.zone_limit (r:=0) (c:=0) (.inl rfl)
  have q:=B.zone_limit (r:=1) (c:=0) (.inl rfl)
  have a:=B.sum
  have b:=B.bisect 0
  have c:=B.bisect 1
  change 7≤rankBits (foldRows w)+rankBits (foldRows w >>> 1)
  simp only [Int.toNat_zero,Int.toNat_one,Nat.shiftRight_zero] at l r
  omega

end

end Torus.Chain
