from flask import Flask, render_template, request, jsonify
import random
import math

app = Flask(__name__)

# Map configuration
MAP_WIDTH = 800
MAP_HEIGHT = 600
STEP_SIZE = 15
GOAL_RADIUS = 20

class Node:
    def __init__(self, x, y, parent=None):
        self.x = x
        self.y = y
        self.parent = parent

def distance(p1, p2):
    return math.hypot(p1.x - p2.x, p1.y - p2.y)

def is_collision(node1, node2, obstacles):
    for obs in obstacles:
        if line_intersects_rect((node1.x, node1.y), (node2.x, node2.y), obs):
            return True
    return False

def line_intersects_rect(p1, p2, rect):
    rx, ry, rw, rh = rect['x'], rect['y'], rect['width'], rect['height']
    
    # Check if endpoints are inside rectangle
    if point_in_rect(p1, rect) or point_in_rect(p2, rect):
        return True
    
    # Check intersection with rectangle edges
    rect_lines = [
        ((rx, ry), (rx + rw, ry)),
        ((rx + rw, ry), (rx + rw, ry + rh)),
        ((rx + rw, ry + rh), (rx, ry + rh)),
        ((rx, ry + rh), (rx, ry))
    ]
    
    for rl_p1, rl_p2 in rect_lines:
        if lines_intersect(p1, p2, rl_p1, rl_p2):
            return True
    return False

def point_in_rect(p, rect):
    x, y = p
    return (rect['x'] <= x <= rect['x'] + rect['width'] and
            rect['y'] <= y <= rect['y'] + rect['height'])

def lines_intersect(p1, p2, p3, p4):
    def ccw(a, b, c):
        return (c[1] - a[1]) * (b[0] - a[0]) > (b[1] - a[1]) * (c[0] - a[0])
    
    return (ccw(p1, p3, p4) != ccw(p2, p3, p4)) and (ccw(p1, p2, p3) != ccw(p1, p2, p4))

def get_random_point():
    return Node(random.uniform(50, MAP_WIDTH-50), random.uniform(50, MAP_HEIGHT-50))

def nearest_node(tree_nodes, random_node):
    nearest = tree_nodes[0]
    min_dist = distance(nearest, random_node)
    
    for node in tree_nodes:
        d = distance(node, random_node)
        if d < min_dist:
            nearest = node
            min_dist = d
    return nearest

def steer(from_node, to_node, max_dist=STEP_SIZE):
    dist = distance(from_node, to_node)
    if dist < max_dist:
        return Node(to_node.x, to_node.y, from_node)
    else:
        theta = math.atan2(to_node.y - from_node.y, to_node.x - from_node.x)
        new_x = from_node.x + max_dist * math.cos(theta)
        new_y = from_node.y + max_dist * math.sin(theta)
        return Node(new_x, new_y, from_node)

def reached_goal(node, goal_node):
    return distance(node, goal_node) < GOAL_RADIUS

def construct_path(node):
    path = []
    while node:
        path.append({'x': node.x, 'y': node.y})
        node = node.parent
    return path[::-1]

def calculate_path_distance(path):
    if len(path) < 2:
        return 0
    
    total_distance = 0
    for i in range(len(path) - 1):
        p1 = path[i]
        p2 = path[i + 1]
        total_distance += math.hypot(p2['x'] - p1['x'], p2['y'] - p1['y'])
    return total_distance

def rrt(start, goal, obstacles, step_size=STEP_SIZE, max_iter=5000):
    start_node = Node(start['x'], start['y'])
    goal_node = Node(goal['x'], goal['y'])
    tree_nodes = [start_node]

    for i in range(max_iter):
        # Goal biasing - 20% chance to sample goal
        if random.random() < 0.2:
            rand_node = Node(goal_node.x, goal_node.y)
        else:
            rand_node = get_random_point()
        
        nearest = nearest_node(tree_nodes, rand_node)
        new_node = steer(nearest, rand_node, step_size)

        if not is_collision(nearest, new_node, obstacles):
            tree_nodes.append(new_node)

            if reached_goal(new_node, goal_node):
                if not is_collision(new_node, goal_node, obstacles):
                    goal_node.parent = new_node
                    path = construct_path(goal_node)
                    return path
    
    return []

@app.route('/')
def index():
    return render_template('index.html')

@app.route('/find_path', methods=['POST'])
def find_path_api():
    try:
        data = request.json
        start = data.get('start')
        goal = data.get('goal')
        obstacles = data.get('obstacles', [])
        step_size = data.get('step_size', STEP_SIZE)
        max_iterations = data.get('max_iterations', 5000)
        
        if not start or not goal:
            return jsonify({'error': 'Missing start or goal coordinates'}), 400

        path = rrt(start, goal, obstacles, step_size, max_iterations)
        
        if not path:
            return jsonify({'error': 'No path found. Try reducing obstacles or increasing iterations.'}), 404
        
        distance = calculate_path_distance(path)
        
        return jsonify({
            'path': path,
            'distance': distance,
            'nodes': len(path),
            'algorithm': 'RRT'
        })
        
    except Exception as e:
        return jsonify({'error': f'Server error: {str(e)}'}), 500

if __name__ == '__main__':
    print("🚗 Vehicle Intelligence Path Planning System")
    print("📍 RRT Algorithm Active")
    print("🌐 Server running at: http://localhost:5000")
    app.run(debug=True, host='0.0.0.0', port=5000)