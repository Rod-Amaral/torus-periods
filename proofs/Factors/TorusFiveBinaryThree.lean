import TorusFiveBinaryParity

/-! Full binary sections when the complementary component is 3 by 9. -/
namespace Torus.BinaryThree
open Finset Tall
abbrev M (n : ℕ) := 2^(n+1)
abbrev N (n : ℕ) := 2^(n+1+n)
abbrev I (n : ℕ) := Fin (2*(M n*3))
abbrev K := ZMod 3
abbrev H (n : ℕ) := ZMod (M n)
abbrev Par := ZMod 2

structure Board (n : ℕ) where
  f : I n → Point
  cap : Cap (M n*3) (N n*9) f

variable {n : ℕ} (B : Board n)

def Board.r (i : I n) : K := (B.f i).1
def Board.z (i : I n) : K := (B.f i).2
def Board.par (i : I n) : Par := (B.f i).2
def Board.x (i : I n) : Par := (B.f i).1
def Board.y (i : I n) : Par := ↑((B.f i).2/2)
def Board.tag (i : I n) := B.y i-B.x i

theorem Board.avoid {i j l : I n} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (left : Line (M n) (N n) (B.f i) (B.f j) (B.f l)) (right : Line 3 9 (B.f i) (B.f j) (B.f l)) : False := by
  have cop : Nat.Coprime (M n*N n) (3*9) :=
    ((show Nat.Coprime 2 (3*9) by decide).pow_left _).mul_left ((show Nat.Coprime 2 (3*9) by decide).pow_left _)
  exact B.cap _ _ _ ij il jl ((Torus.split cop _ _ _).mpr ⟨left,right⟩)

theorem Board.vertical3 {i j l : I n} (e : B.r j = B.r i) (f : B.r l = B.r i) :
    Line 3 9 (B.f i) (B.f j) (B.f l) := by
  have E := (ZMod.intCast_eq_intCast_iff _ _ 3).mp e
  have F := (ZMod.intCast_eq_intCast_iff _ _ 3).mp f
  refine ⟨(B.f j).2-(B.f i).2,(B.f l).2-(B.f i).2,0,1,?_,by simp,?_,by simp⟩
  · simpa using E.sub_right (B.f i).1
  simpa using F.sub_right (B.f i).1

theorem uniform_size {q t : ℕ} [NeZero q] (w : I n → ZMod q) (e : q*t=2*(M n*3))
    (upper : ∀ a, (part univ w a).card ≤ t) (u : ZMod q) : (part univ w u).card = t := by
  have sum : ∑ a, (part univ w a).card = ∑ _ : ZMod q, t := by
    rw [Average.total]
    simp [I,e]
  exact (Finset.sum_eq_sum_iff_of_le (fun a _ => upper a)).mp sum u (mem_univ _)


theorem Board.slice (k : K) :
    ∃ g : Shear.Ix 2 (n+1) → I n, Function.Injective g ∧ (∀ j, B.r (g j)=k) ∧
      Shear.First (a:=n) (fun j => B.f (g j)) := by
  let S (v : K) := part univ B.r v
  have cap (v : K) (m) (e : Fin m ≃ ↥(S v)) : Cap (M n) (N n) (fun j => B.f (e j)) := by
    have rr (j) := (mem_part.mp (e j).property).2
    have inj : Function.Injective (fun j => (e j).val) := fun _ _ he => e.injective (Subtype.ext he)
    intro i j l ij il jl h
    exact B.avoid (inj.ne ij) (inj.ne il) (inj.ne jl) h
      (B.vertical3 ((rr j).trans (rr i).symm) ((rr l).trans (rr i).symm))
  have card : (S k).card = 2*M n :=
    uniform_size B.r (by ring) (fun v =>
      row_bound (by unfold M;positivity : 0 < M n) ⟨_,cap v _ (equivFin (S v)).symm⟩) k
  let e := (equivFinOfCardEq card).symm
  exact ⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he),
    fun j => (mem_part.mp (e j).property).2,cap k _ e⟩

theorem Board.cross {i j : I n} (r : B.r i = B.r j) (p : B.par i ≠ B.par j) :
    B.z i ≠ B.z j := by
  intro z
  have odd : ¬ (B.f i).2 ≡ (B.f j).2 [ZMOD (2:ℕ)] :=
    fun h => p ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  obtain ⟨c,hc⟩ := shift (a:=n+1) Nat.prime_two (by omega) odd (↑(B.f i).1) (↑(B.f j).1)
  let w (k : I n) : H n := (B.f k).1-c*↑(B.f k).2
  let S (v : H n) := part univ w v
  have cap (v : H n) (m) (e : Fin m ≃ ↥(S v)) : Cap 3 9 (fun j => B.f (e j)) := by
    have inj : Function.Injective (fun j => (e j).val) := fun _ _ he => e.injective (Subtype.ext he)
    intro u v' l uv ul vl h
    have line := tilt (n:=M n) (b:=N n) B.f univ 1 (by simp [Int.ModEq]) c v
    simp only [Int.ediv_one] at line
    exact B.avoid (inj.ne uv) (inj.ne ul) (inj.ne vl)
      (line _ (e u).property _ (e v').property _ (e l).property) h
  have card : (S (w i)).card = 6 :=
    uniform_size w (by ring) (fun v =>
      row_bound (by decide : 0 < 3) ⟨_,cap v _ (equivFin (S v)).symm⟩) (w i)
  let e := (equivFinOfCardEq card).symm
  have eq : w i = w j := hc
  obtain ⟨a,ha⟩ := e.surjective ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨b,hb⟩ := e.surjective ⟨j,mem_part.mpr ⟨mem_univ _,eq.symm⟩⟩
  have ia : (e a).val = i := congrArg Subtype.val ha
  have ib : (e b).val = j := congrArg Subtype.val hb
  have u := BinaryCases.Six.distinct (cap _ _ e) (show xy 3 (B.f (e a)) = xy 3 (B.f (e b)) by
    rw [ia,ib];exact Prod.ext r z)
  exact p (congrArg B.par (ia.symm.trans ((congrArg (fun x => (e x).val) u).trans ib)))


#print axioms Board.cross
end Torus.BinaryThree
