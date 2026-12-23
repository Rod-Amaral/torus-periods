import TorusFiveEightRectRows

namespace Torus.Rectangle8
open Finset
variable (B : Board)

abbrev shrink (v : Point) : Point := (v.1,v.2/2)

theorem compress {α : Type} (f : α → Point) (h : Cap 8 16 f)
    (all : ∀ i j, ((f i).2:P) = ((f j).2:P)) : Cap 8 8 (fun i => shrink (f i)) := by
  intro i j k ij ik jk line
  apply h i j k ij ik jk
  obtain ⟨a,b,t,u,ax,ay,bx,by'⟩ := line
  have move {v : α} {c : ℤ} (he : (f v).2/2 - (f i).2/2 ≡ c*u [ZMOD (8:ℕ)]) :
      (f v).2-(f i).2 ≡ c*(2*u) [ZMOD (16:ℕ)] := by
    have eq : (f v).2-(f i).2 = 2*((f v).2/2-(f i).2/2) := by
      have d := Int.emod_add_mul_ediv (f v).2 2
      have e : (f v).2 ≡ (f i).2 [ZMOD (2:ℕ)] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp (all v i)
      rw [show (f v).2%2 = (f i).2%2 from e] at d
      linear_combination Int.emod_add_mul_ediv (f i).2 2 - d
    rw [eq,mul_left_comm]
    exact he.mul_left' (c:=2)
  exact ⟨a,b,t,2*u,ax,move ay,bx,move by'⟩

theorem Board.par (i : I) : B.p i = ((B.f i).2:P) := by
  rw [Board.p,Board.y,map_intCast]

theorem Board.both (p : P) : ∃ i, B.p i=p := by
  by_contra! h
  have sm : HasCap 8 8 12 := by
    refine ⟨_,compress B.f B.cap ?_⟩
    intro i j
    rw [← B.par,← B.par]
    exact (by decide : ∀ a b t : P, a ≠ t → b ≠ t → a = b) _ _ p (h i) (h j)
  exact (by decide : ¬ 12 ≤ 9) ((le_tau (by decide) sm).trans Torus.Eight.upper8)

theorem Board.four : ∃ p, (B.out p).card = 8 := by
  have flip {p q : P} (d : p ≠ q) : B.out p = B.row q := by
    ext i
    rw [B.inO,B.inR]
    exact (by decide : ∀ a b c : P, b≠c → (a≠b ↔ a=c)) _ _ _ d
  have z := B.split 0
  rw [flip (q:=1) (by decide)] at z
  have get {p q : P} (d : p ≠ q) (large : 6 ≤ (B.row p).card) : (B.out q).card=8 := by
    have sm := B.no_middle p large
    have both := B.split p
    obtain ⟨i,hi⟩ := B.both q
    have w := B.room i
    rw [hi] at w
    rw [flip d.symm] at w ⊢
    omega
  by_cases h : 6 ≤ (B.row 0).card
  · exact ⟨1,get (by decide) h⟩
  exact ⟨0,get (p:=1) (by decide) (by omega)⟩

theorem Board.pair : ∃ i j : I, i≠j ∧ B.p j=B.p i ∧ (B.out (B.p i)).card=8 ∧
    2*(B.x j-B.x i) ≠ 0 ∧ (long (B.d i j)).card=0 := by
  obtain ⟨p,hp⟩ := B.four
  have size := B.split p
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := triple (show 3 ≤ (B.row p).card by omega)
  simp only [B.inR] at hi hj hk
  have all {u v : I} (uv : u ≠ v) (hu : B.p u=p) (hv : B.p v=p) :
      (long (B.d u v)).card=0 ∧ B.x v≠B.x u := by
    have sm := B.one uv (hv.trans hu.symm)
    rw [hu,hp] at sm
    have z : (long (B.d u v)).card=0 := by omega
    refine ⟨z,fun e => ?_⟩
    have mem : 0 ∈ long (B.d u v) := by simp [long,e]
    exact (notMem_empty 0) ((card_eq_zero.mp z) ▸ mem)
  have a := all ij hi hj
  have b := all ik hi hk
  have c := all jk hj hk
  rcases two_only (B.x j-B.x i) (B.x k-B.x i) (sub_ne_zero.mpr a.2) (sub_ne_zero.mpr b.2)
      (by rw [Ne,sub_left_inj];exact Ne.symm c.2) with g|g
  · exact ⟨i,j,ij,hj.trans hi.symm,by rwa [hi],g,a.1⟩
  exact ⟨i,k,ik,hk.trans hi.symm,by rwa [hi],g,b.1⟩

theorem Board.all_slopes (i : I) (h : (B.out (B.p i)).card=8) (t : H) :
    ∃ j, B.p j ≠ B.p i ∧ t ∈ long (B.d i j) := by
  have pd : (B.out (B.p i) : Set I).PairwiseDisjoint (fun j => long (B.d i j)) := by
    intro j hj k hk jk
    exact B.cleanL (fun e => (B.inO _ _ |>.mp hj) (congrArg B.p e.symm))
      (fun e => (B.inO _ _ |>.mp hk) (congrArg B.p e.symm)) jk
  have full : (B.out (B.p i)).biUnion (fun j => long (B.d i j)) = univ := by
    apply eq_univ_of_card
    rw [card_biUnion pd,eight]
    exact le_antisymm (B.budget long B.cleanL i _ (by simp)) (h ▸ B.far i)
  have hit := mem_biUnion.mp (show t ∈ _ from full.symm ▸ mem_univ t)
  exact ⟨hit.choose,(B.inO _ _).mp hit.choose_spec.1,hit.choose_spec.2⟩

#print axioms Board.pair
end Torus.Rectangle8
