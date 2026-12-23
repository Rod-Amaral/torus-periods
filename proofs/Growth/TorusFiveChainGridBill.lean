import TorusFiveChainGridSlice
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section
variable (B:Board) {i j k:I23} {c r d:ℤ}

def weight (x y:ℕ) := (rays ((x:H),(y:H))).card

theorem Board.wt (i j:I23) : B.cost i j =
    weight ((B.x j-B.x i)%16).toNat ((B.y j-B.y i)%16).toNat:=by
  have E (z:ℤ) : (↑(z%16).toNat:H)=(z:H):=by
    rw [←Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
    unfold Int.ModEq;norm_num;omega
  unfold cost weight
  rw [E,E,Int.cast_sub,Int.cast_sub]
  rfl

theorem bills : ∀x y:Fin 16,
    (y.val%2=1→1≤weight x y) ∧
    (x.val%2=0→y.val%4=2→2≤weight x y) ∧
    (x.val%4=0→y.val%8=4→4≤weight x y) ∧
    (x.val%2=0→y.val%2=0→weight x y<2→x.val≠0 ∧ y.val%4=0) ∧
    (x.val%4=0→y.val%4=0→0<weight x y→4≤weight x y):=by decide +kernel

theorem Board.rules (i j:I23) :
    (B.y j%2≠B.y i%2→1≤B.cost i j) ∧
    (B.x j%2=B.x i%2→B.y j%2=B.y i%2→B.y j%4≠B.y i%4→2≤B.cost i j) ∧
    (B.x j%4=B.x i%4→B.y j%4=B.y i%4→B.y j%8≠B.y i%8→4≤B.cost i j) ∧
    (B.x j%2=B.x i%2→B.y j%2=B.y i%2→B.cost i j<2→
      B.x j%16≠B.x i%16 ∧ B.y j%4=B.y i%4) ∧
    (B.x j%4=B.x i%4→B.y j%4=B.y i%4→0<B.cost i j→4≤B.cost i j):=by
  rw [B.wt]
  have E:=bills ⟨((B.x j-B.x i)%16).toNat,by omega⟩ ⟨((B.y j-B.y i)%16).toNat,by omega⟩
  dsimp only at E
  obtain ⟨e,f,g,h,l⟩:=E
  refine ⟨fun _=>e (by omega),fun _ _ _=>f (by omega) (by omega),
    fun _ _ _=>g (by omega) (by omega),?_,fun _ _=>l (by omega) (by omega)⟩
  intro _ _ s
  have u:=h (by omega) (by omega) s
  omega

theorem Board.spend (i:I23) (s:Finset I23) (hi:i∉s) (a:∀j∈s,B.y j%2=B.y i%2)
    (c:ℤ) (ne:B.y i%2≠c) :
    (B.band c).card+∑j ∈ s,B.cost i j ≤ 16:=by
  have dis:Disjoint (B.band c) s:=by
    refine disjoint_left.mpr fun j hj js=>ne ((a j js).symm.trans ((B.band_mem c j).mp hj))
  calc
    _ ≤ (∑j∈B.band c,B.cost i j)+∑j∈s,B.cost i j:=by
      apply Nat.add_le_add_right
      calc
        _=∑_j ∈ B.band c,(1:ℕ):=by simp
        _≤_:=sum_le_sum fun j hj=>(B.rules i j).1 (by rw [(B.band_mem c j).mp hj];exact ne.symm)
    _ = ∑j ∈ B.band c ∪ s,B.cost i j:=(sum_union dis).symm
    _ ≤ _:=by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>Nat.zero_le _)) (B.bound i)
      intro j hj
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      rintro rfl
      rcases mem_union.mp hj with b|b
      · exact ne ((B.band_mem _ _).mp b)
      exact hi b

theorem Board.single (h:i≠j) (y:B.y j%2=B.y i%2) (c:ℤ) (ne:B.y i%2≠c) :
    (B.band c).card+B.cost i j≤16:=by
  simpa using B.spend i {j} (by simpa) (by simpa) c ne

theorem Board.two (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (y:B.y j%2=B.y i%2) (w:B.y k%2=B.y i%2) (h:B.y i%2=0) :
    (B.band 1).card+B.cost i j+B.cost i k≤16:=by
  have u:=B.spend i {j,k} (by simp [ij,ik]) (by simp [y,w]) 1 (by omega)
  simpa [sum_pair jk,add_assoc] using u
end

end Torus.Chain
