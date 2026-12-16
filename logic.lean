
namespace ArgumentModel

-- ==========================================
-- 価値の定義
-- ==========================================

inductive Value where
  | womanDignity
  | manDignity
  | rescue
  deriving DecidableEq

-- 価値の順位
variable (rank : Value → Nat)

-- 価値の大小関係
def Higher (x y : Value) : Prop :=
  rank x > rank y

-- 価値の等価関係
def SameValue (x y : Value) : Prop :=
  rank x = rank y

-- ==========================================
-- 前提 P1・P2
-- ==========================================

-- P1：尊厳は救護に優先する
def P1 (rank : Value → Nat) : Prop :=
  Higher rank Value.womanDignity Value.rescue

-- P2：女性と男性の尊厳は同価値である
def P2 (rank : Value → Nat) : Prop :=
  SameValue rank Value.womanDignity Value.manDignity

-- ==========================================
-- 最上位の価値
-- ==========================================

-- Top：双方の尊厳が救護より上位にある
def Top (rank : Value → Nat) : Prop :=
  Higher rank Value.womanDignity Value.rescue ∧
  Higher rank Value.manDignity Value.rescue

-- P1・P2からTopを導出
theorem deriveTop
    (rank : Value → Nat)
    (h1 : P1 rank)
    (h2 : P2 rank) :
    Top rank := by
  constructor
  · exact h1
  · change rank Value.manDignity > rank Value.rescue
    change rank Value.womanDignity =
      rank Value.manDignity at h2
    rw [← h2]
    exact h1

-- ==========================================
-- 行為と尊厳の保護
-- ==========================================

variable {A Dw Dm : Prop}
variable {O : Prop → Prop}

-- P3：AED使用は双方の尊厳を満たさない
-- A → ¬(Dw ∧ Dm)

-- P4：AED不使用なら双方の尊厳が守られる
-- ¬A → (Dw ∧ Dm)

-- P5：最上位の価値を満たす行為は義務となる

-- ==========================================
-- 導出：O(¬A)
-- ==========================================

theorem derive
    (rank : Value → Nat)
    (h1 : P1 rank)
    (h2 : P2 rank)
    (p4 : ¬A → Dw ∧ Dm)
    (p5 : Top rank →
      (¬A → Dw ∧ Dm) → O (¬A)) :
    O (¬A) :=
  p5 (deriveTop rank h1 h2) p4

-- ==========================================
-- P3によるAED使用の排除
-- ==========================================

theorem reject_A
    (p3 : A → ¬(Dw ∧ Dm)) :
    (Dw ∧ Dm) → ¬A := by
  intro hBoth hA
  exact p3 hA hBoth

-- ==========================================
-- 帰謬法：P1の棄却
-- ==========================================

theorem reject_P1
    (rank : Value → Nat)
    (h2 : P2 rank)
    (p3 : A → ¬(Dw ∧ Dm))
    (p4 : ¬A → Dw ∧ Dm)
    (p5 : Top rank →
      (¬A → Dw ∧ Dm) → O (¬A))
    (unacceptable : ¬ O (¬A)) :
    ¬ P1 rank := by
  intro h1
  apply unacceptable
  exact derive rank h1 h2 p4 p5

end ArgumentModel
